import ClassicalFPP.SectionFourTwoLineMultiplicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The opposite-unipotent integral in the actual two-line rotation coordinates. -/

noncomputable section

open Matrix MeasureTheory Set Langlands.RealCoveringGroups
open scoped Interval Matrix.Norms.Operator

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

private abbrev SL₂ := RealCoveringGroup.RealSL 2

/-- The opposite unipotent matrix has lower-left entry equal to its parameter. -/
def twoLineOppositeUnipotent (x : ℝ) : SL₂ :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩

/-- The positive upper triangular factor in the two-line Bruhat cell. -/
def twoLineBruhatTriangular (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) : SL₂ :=
  ⟨!![Real.sin t, Real.cos t; 0, (Real.sin t)⁻¹], by
    simp [Matrix.det_fin_two, (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']⟩

/-- In two-line rotation coordinates the opposite unipotent parameter is
the cotangent of the rotation angle. -/
theorem twoLineOppositeUnipotent_factorization (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) :
    twoLineOppositeUnipotent (Real.tan (Real.pi / 2 - t)) * sl2Rotation (Real.pi / 2) =
      twoLineBruhatTriangular t ht * sl2Rotation t := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have htan : Real.tan (Real.pi / 2 - t) = Real.cos t / Real.sin t := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [twoLineOppositeUnipotent, twoLineBruhatTriangular, sl2Rotation, Matrix.mul_apply,
      Fin.sum_univ_two, Real.cos_pi_div_two, Real.sin_pi_div_two, htan]
  all_goals simp [hs, div_eq_mul_inv, mul_comm] <;> nlinarith [Real.sin_sq_add_cos_sq t]

/-- The change of variable from opposite-unipotent Haar coordinate to
the compact rotation has absolute derivative $(\sin t)^{-2}$. -/
theorem twoLine_rotation_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : ℝ → W) :
    (∫ x : ℝ, g x) =
      ∫ t in Ioo 0 Real.pi, (1 / Real.sin t ^ 2) • g (Real.tan (Real.pi / 2 - t)) := by
  let a (t : ℝ) := Real.pi / 2 - t
  have ha : MapsTo a (Ioo 0 Real.pi) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro t ht
    exact ⟨by dsimp [a]; linarith [ht.2], by dsimp [a]; linarith [ht.1]⟩
  have hinj : InjOn (fun t ↦ Real.tan (a t)) (Ioo 0 Real.pi) := by
    intro t ht u hu h
    have he := Real.injOn_tan (ha ht) (ha hu) h
    dsimp [a] at he
    linarith
  have himage : (fun t ↦ Real.tan (a t)) '' Ioo 0 Real.pi = (univ : Set ℝ) := by
    apply eq_univ_of_forall
    intro x
    refine ⟨a (Real.arctan x), ?_, ?_⟩
    · have h := Real.arctan_mem_Ioo x
      exact ⟨by dsimp [a]; linarith [h.2], by dsimp [a]; linarith [h.1]⟩
    · have he : a (a (Real.arctan x)) = Real.arctan x := by simp [a]
      change Real.tan (a (a (Real.arctan x))) = x
      rw [he, Real.tan_arctan]
  have hd (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) :
      HasDerivWithinAt (fun t ↦ Real.tan (a t)) (-(1 / Real.sin t ^ 2)) (Ioo 0 Real.pi) t := by
    have ha' : HasDerivAt a (-1) t := (hasDerivAt_id t).const_sub (Real.pi / 2)
    have h := (Real.hasDerivAt_tan_of_mem_Ioo (ha ht)).comp t ha'
    change HasDerivAt (fun u ↦ Real.tan (a u)) ((1 / Real.cos (a t) ^ 2) * (-1)) t at h
    rw [show Real.cos (a t) = Real.sin t from Real.cos_pi_div_two_sub t, mul_neg, mul_one] at h
    exact h.hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj g
  rw [himage, Measure.restrict_univ] at h
  refine h.trans (setIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ ?_))
  simp only [abs_neg, abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg (Real.sin t))), a]

/-- For an induced section, normalized left equivariance contributes the
power $(\sin t)^{s+1}$ on the upper triangular factor. Thus the actual
opposite-unipotent integral at the Weyl representative is the compact
integral with density $(\sin t)^{s-1}$. -/
theorem twoLine_oppositeUnipotent_integral_eq_compact
    {G W : Type*} [Group G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : SL₂ →* G) (s : ℝ) (f : G → W) (u : G)
    (hf : ∀ t (ht : t ∈ Ioo 0 Real.pi),
      f (Φ (twoLineBruhatTriangular t ht) * (Φ (sl2Rotation t) * u)) =
        Real.sin t ^ (s + 1) • f (Φ (sl2Rotation t) * u)) :
    (∫ x : ℝ, f (Φ (twoLineOppositeUnipotent x * sl2Rotation (Real.pi / 2)) * u)) =
      ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (s - 1) • f (Φ (sl2Rotation t) * u) := by
  rw [twoLine_rotation_integral, intervalIntegral.integral_of_le Real.pi_pos.le,
    ← restrict_Ioo_eq_restrict_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [twoLineOppositeUnipotent_factorization t ht, map_mul, mul_assoc, hf t ht, smul_smul]
  congr 1
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
  congr 1
  ring

/-- At the identity the opposite-unipotent integral on a compact
multiplicity map depends only on its Frobenius evaluation. The inducing
character and the rotation are taken along the specified group homomorphism. -/
theorem twoLine_oppositeUnipotent_integral_on_frobenius
    {G P K V W : Type*} [Group G] [Group P] [Group K] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    (p : P →* G) (k : K →* G) (Φ : SL₂ →* G)
    (σ : Representation ℂ P W) (τ : Representation ℂ K V) (r : ℝ → K)
    (hr : ∀ t, k (r t) = Φ (sl2Rotation t)) (s : ℝ)
    (b : ∀ t, t ∈ Ioo 0 Real.pi → P)
    (hb : ∀ t (ht : t ∈ Ioo 0 Real.pi), p (b t ht) = Φ (twoLineBruhatTriangular t ht))
    (hσ : ∀ t (ht : t ∈ Ioo 0 Real.pi) w,
      σ (b t ht) w = Real.sin t ^ (s + 1) • w)
    (F : τ.IntertwiningMap ((Representation.coind p σ).comp k)) (v : V) :
    (∫ a : ℝ, (F v).val (Φ (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)))) =
      ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
        (F (τ (r t) v)).val 1 := by
  have h := twoLine_oppositeUnipotent_integral_eq_compact Φ s (F v).val 1
    (fun t ht ↦ by
      rw [← hb t ht]
      exact ((F v).property (b t ht) _).trans (hσ t ht _))
  simp only [mul_one] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro t _
  change Real.sin t ^ (s - 1) • (F v).val (Φ (sl2Rotation t)) = _
  rw [← hr t, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have he := congrArg (fun f : Representation.coindV p σ ↦ f.val 1)
    (F.isIntertwining τ ((Representation.coind p σ).comp k) (r t) v)
  change (F (τ (r t) v)).val 1 = (F v).val (1 * k (r t)) at he
  rw [one_mul] at he
  exact congrArg (fun w : W ↦ ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • w) he.symm

local notation "B₂" => typeAUpperTriangularSubgroup (Fin 2)
local notation "G₂" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "Φ₂" => (Matrix.SpecialLinearGroup.toGL :
  Matrix.SpecialLinearGroup (Fin 2) ℝ →* G₂)

/-- The Bruhat triangular factor as a point of the original real Borel. -/
def twoLineBruhatBorel (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) : B₂ :=
  ⟨Φ₂ (twoLineBruhatTriangular t ht), by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | rfl⟩

/-- A continuous homomorphism to a discrete group is trivial on the
positive triangular factors of the two-line Bruhat cell. -/
theorem twoLineBruhatBorel_discrete_eq_one
    {M : Type*} [Group M] [TopologicalSpace M] [DiscreteTopology M]
    (m : B₂ →* M) (hm : Continuous m) (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) :
    m (twoLineBruhatBorel t ht) = 1 := by
  let b (u : Ioo (0 : ℝ) Real.pi) := twoLineBruhatBorel u.val u.property
  have hb : Continuous b := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    change Continuous (fun u : Ioo (0 : ℝ) Real.pi ↦
      (!![Real.sin u.val, Real.cos u.val; 0, (Real.sin u.val)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ))
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hs := Real.continuous_sin.comp (continuous_subtype_val :
      Continuous (Subtype.val : Ioo (0 : ℝ) Real.pi → ℝ))
    have hi := hs.inv₀ (fun u ↦ (Real.sin_pos_of_pos_of_lt_pi u.property.1 u.property.2).ne')
    fin_cases i <;> fin_cases j
    · exact hs
    · exact Real.continuous_cos.comp continuous_subtype_val
    · exact continuous_const
    · exact hi
  have hc : PreconnectedSpace (Ioo (0 : ℝ) Real.pi) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hmid : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h₁ : twoLineBruhatBorel (Real.pi / 2) hmid = 1 := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoLineBruhatBorel, twoLineBruhatTriangular, Matrix.SpecialLinearGroup.toGL]
  have he := hc.constant (hm.comp hb) (x := ⟨t, ht⟩) (y := ⟨Real.pi / 2, hmid⟩)
  change m (twoLineBruhatBorel t ht) = m (twoLineBruhatBorel (Real.pi / 2) hmid) at he
  rwa [h₁, map_one] at he

/-- The actual normalized inducing character on the positive triangular
factor is the $(x-y+1)$ power of its first diagonal entry. -/
theorem twoLineBruhatBorel_normalizedInducing
    {M W : Type*} [Group M] [AddCommGroup W] [Module ℂ W]
    (m : B₂ →* M) (δ : Representation ℂ M W) (x y t : ℝ) (ht : t ∈ Ioo 0 Real.pi)
    (hδ : δ (m (twoLineBruhatBorel t ht)) = 1) (v : W) :
    normalizedInducingRepresentation m typeAUpperTriangularLog δ
      {twoLinePositiveRoot} (twoLineParameter x y) (twoLineBruhatBorel t ht) v =
        (((Real.sin t ^ (x - y + 1) : ℝ) : ℂ)) • v := by
  let a := (typeAUpperTriangularLog (twoLineBruhatBorel t ht)).toAdd
  have h₀ : a 0 = Real.log (Real.sin t) := rfl
  have h₁ : a 1 = -Real.log (Real.sin t) := Real.log_inv _
  have hReal : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [Real.rpow_def_of_pos hReal, Complex.ofReal_exp]
  change Complex.exp (((twoLineParameter x y) + (1 / 2 : ℝ) •
    (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ ({twoLinePositiveRoot} : Finset _), α)) a) •
      δ (m (twoLineBruhatBorel t ht)) v = _
  rw [hδ, Module.End.one_apply]
  congr 2
  simp only [Finset.sum_singleton, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Algebra.linearMap_apply, twoLineParameter, twoLinePositiveRoot,
    LinearMap.coe_mk, AddHom.coe_mk, h₀, h₁]
  simp only [Algebra.smul_def, RCLike.algebraMap_eq_ofReal, Complex.coe_algebraMap]
  push_cast
  ring

/-- The literal opposite-unipotent integral for an equivariant function of
the original two-line principal series is its compact sine integral. -/
theorem twoLine_normalizedOppositeUnipotent_integral
    {M W : Type*} [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    (m : B₂ →* M) (hm : Continuous m) (δ : Representation ℂ M W) (x y : ℝ)
    (f : Representation.coindV (B₂).subtype
      (normalizedInducingRepresentation m typeAUpperTriangularLog δ
        {twoLinePositiveRoot} (twoLineParameter x y))) (u : G₂) :
    (∫ a : ℝ, f.val (Φ₂ (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)) * u)) =
      ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (x - y - 1) : ℝ) : ℂ) •
        f.val ((twoLineCompactRotation t).val * u) := by
  have hrot (t : ℝ) : Φ₂ (sl2Rotation t) = (twoLineCompactRotation t).val :=
    Units.ext (twoLineCompactRotation_defining_matrix t).symm
  have h := twoLine_oppositeUnipotent_integral_eq_compact Φ₂ (x - y) f.val u
    (fun t ht ↦ by
      have hv := f.property (twoLineBruhatBorel t ht) (Φ₂ (sl2Rotation t) * u)
      rw [twoLineBruhatBorel_normalizedInducing m δ x y t ht (by rw [twoLineBruhatBorel_discrete_eq_one m hm t ht, map_one])] at hv
      exact hv.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm)
  rw [h]
  apply intervalIntegral.integral_congr
  intro t _
  change Real.sin t ^ (x - y - 1) • f.val (Φ₂ (sl2Rotation t) * u) = _
  rw [hrot]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

open scoped ContDiff Manifold SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

local notation "K₂" => typeAGeneralLinearOrthogonalSubgroup (Fin 2)
local notation "I_G" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "O₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 2) ℝ)
local notation "I_K" => 𝓘(ℝ, ↥O₂)

private local instance : ChartedSpace ↥O₂ K₂ := typeAOrthogonalChartedSpace (0 : Fin 2)
private local instance (U : Type*) [AddCommGroup U] [Module ℂ U] : Module ℝ U :=
  Module.restrictScalars ℝ ℂ U
private local instance (U : Type*) [AddCommGroup U] [Module ℂ U] : IsScalarTower ℝ ℂ U :=
  IsScalarTower.restrictScalars ℝ ℂ U

set_option backward.isDefEq.respectTransparency false in
/-- The original normalized two-line operator, specified by its
opposite-unipotent integral, is injective on the entire detecting
multiplicity space when the compact rotation has level at most two
and the relative parameter exceeds one. -/
theorem twoLineNormalizedOppositeUnipotent_multiplicity_injective
    {M W U : Type*} [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
    [AddCommGroup U] [Module ℂ U]
    (m : B₂ →* M) (hm : Continuous m) (δ : Representation ℂ M W)
    (μ₀ : Representation ℂ K₂ W) (x y : ℝ) (hs : 1 < x-y)
    (κ : ℝ) (hκ : κ = 0 ∨ κ = 1)
    (hU : Module.Finite ℂ U) (τ : Representation ℂ K₂ U)
    (hτ : IsSmoothFiniteRepresentation (I := I_K) hU τ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hU τ hτ
      (rootCompactGenerator (I := I_K) twoLineCompactRotation
        twoLineCompactRotation_geometry.2.1)).HasEigenvalue z → ‖z‖ ≤ 2) :
    let P := normalizedPrincipalSeries I_G B₂ K₂ m typeAUpperTriangularLog δ
      {twoLinePositiveRoot} (twoLineParameter x y)
    let Q := normalizedPrincipalSeries I_G B₂ K₂ m typeAUpperTriangularLog δ
      {twoLinePositiveRoot} (twoLineParameter y x)
    ∀ (T : P.toRepresentation.IntertwiningMap Q.toRepresentation),
      (∀ (f : P.toSubmodule) (u : K₂), (T f).val.val (u : G₂) =
        (centeredSineKernelMoment (x-y) κ)⁻¹ • μ₀ (twoLineCompactRotation (-(Real.pi / 2)))
          (∫ a : ℝ, f.val.val (Φ₂ (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)) * u.val))) →
      Function.Injective (fun F : τ.IntertwiningMap P.toRepresentation ↦ T.comp F) := by
  intro P Q T hT
  apply twoLinePrincipalIntegral_multiplicity_injective m δ μ₀ x y hs κ hκ hU τ hτ hlevel T
  intro f u
  rw [hT f u, twoLine_normalizedOppositeUnipotent_integral m hm δ x y f.val u.val]
  rfl

end ClassicalFPP.SectionFour

