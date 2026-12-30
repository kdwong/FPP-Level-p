import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialParabolicComparison
import ClassicalFPP.SectionFourLemma47StandardModule
import ClassicalFPP.SectionFourPlaneDiscreteSeriesHermitian
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section
open Langlands.HarishChandra

open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour.RealPlane
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation:max "P" n:arg => originalSymplecticCartanPair n
local notation:max "M" n:arg => symplecticComplexification («I» := Fin n)

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ a, 0 < d a) (he : Function.Injective d)

local notation "x" => lemma47SplitAxis I e d
local notation "L" => lemma47SplitLeviPair x
local notation "q" => lemma47SplitParabolicMatrixLie (S := ℝ) x
local notation "l" => lemma47OriginalSplitLeviLie n x
local notation:max "Yℓ" Y:arg =>
  lemma47OriginalSplitLeviProjection n x (lemma47SplitRealParabolicTangent x Y)

private def HasPositiveRealForm (Z : Representations L) : Prop :=
  ∃ h : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ, h.IsSymm ∧
    (∀ v ≠ 0, 0 < (h v v).re) ∧
    ∀ (Y : q) v w, h (Z.action (Yℓ Y) v) w + h v (Z.action (Yℓ Y) w) = 0

@[instance_reducible]
private def innerCoreOfPositiveForm {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : h.IsSymm) (hp : ∀ v ≠ 0, 0 < (h v v).re) :
    InnerProductSpace.Core ℂ V where
  inner v w := h v w
  conj_inner_symm v w := hs.eq w v
  re_inner_nonneg v := by
    by_cases hv : v = 0
    · subst v
      change 0 ≤ (h 0 0).re
      simp
    · exact (hp v hv).le
  add_left v w z := by rw [map_add, LinearMap.add_apply]
  smul_left v w a := by rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  definite v hv := by
    by_contra hv'
    have hpos := hp v hv'
    change h v v = 0 at hv
    rw [hv, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos

set_option maxHeartbeats 800000 in
private theorem hasPositiveRealForm_tensor {V W : Representations L}
    (hV : HasPositiveRealForm e d V) (hW : HasPositiveRealForm e d W) :
    HasPositiveRealForm e d (Representations.rationalTensorProduct V W) := by
  obtain ⟨f, hfs, hfp, hfa⟩ := hV
  obtain ⟨g, hgs, hgp, hga⟩ := hW
  let F := innerCoreOfPositiveForm f hfs hfp
  let G := innerCoreOfPositiveForm g hgs hgp
  letI : NormedAddCommGroup V.V := F.toNormedAddCommGroup
  letI : NormedAddCommGroup W.V := G.toNormedAddCommGroup
  letI : InnerProductSpace ℂ V.V := InnerProductSpace.ofCore F.toCore
  letI : InnerProductSpace ℂ W.V := InnerProductSpace.ofCore G.toCore
  let h := innerₛₗ ℂ (E := V.V ⊗[ℂ] W.V)
  have ht (a a' : V.V) (b b' : W.V) :
      h (a ⊗ₜ[ℂ] b) (a' ⊗ₜ[ℂ] b') = f a a' * g b b' :=
    TensorProduct.inner_tmul ℂ a a' b b'
  have hp (u : V.V ⊗[ℂ] W.V) (hu : u ≠ 0) : 0 < (h u u).re :=
    (re_inner_self_pos (𝕜 := ℂ) («x» := u)).2 hu
  have hs : h.IsSymm := ⟨fun u v ↦ inner_conj_symm v u⟩
  refine ⟨h, hs, hp, ?_⟩
  intro Y u v
  let A : Module.End ℂ (V.V ⊗[ℂ] W.V) :=
    (Representations.rationalTensorProduct V W).action (Yℓ Y)
  change h (A u) v + h u (A v) = 0
  have hA (a : V.V) (b : W.V) :
      A (a ⊗ₜ[ℂ] b) = V.action (Yℓ Y) a ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] W.action (Yℓ Y) b :=
    Representations.rationalTensorProduct_action_tmul V W (Yℓ Y) a b
  have hsimple (a c : V.V) (b d : W.V) :
      h (A (a ⊗ₜ[ℂ] b)) (c ⊗ₜ[ℂ] d) +
        h (a ⊗ₜ[ℂ] b) (A (c ⊗ₜ[ℂ] d)) = 0 := by
    refine (congrArg₂ (fun z₁ z₂ : V.V ⊗[ℂ] W.V ↦
      h z₁ (c ⊗ₜ[ℂ] d) + h (a ⊗ₜ[ℂ] b) z₂) (hA a b) (hA c d)).trans ?_
    simp only [map_add, LinearMap.add_apply, ht]
    calc
      _ = (f (V.action (Yℓ Y) a) c + f a (V.action (Yℓ Y) c)) * g b d +
          f a c * (g (W.action (Yℓ Y) b) d + g b (W.action (Yℓ Y) d)) := by ring
      _ = 0 := by rw [hfa Y, hga Y, zero_mul, mul_zero, zero_add]
  have hrow (a : V.V) (b : W.V) : h (A (a ⊗ₜ[ℂ] b)) + (h (a ⊗ₜ[ℂ] b)).comp A = 0 := by
    apply TensorProduct.ext'
    intro c d
    exact hsimple a c b d
  have hcol : (h.flip v).comp A + h.flip (A v) = 0 := by
    apply TensorProduct.ext'
    intro a b
    exact DFunLike.congr_fun (hrow a b) v
  exact DFunLike.congr_fun hcol u

private theorem hasPositiveRealForm_fold (xs : List (Representations L)) (Z : Representations L)
    (hZ : HasPositiveRealForm e d Z) (hxs : ∀ X ∈ xs, HasPositiveRealForm e d X) :
    HasPositiveRealForm e d (xs.foldr Representations.rationalTensorProduct Z) := by
  induction xs with
  | nil => exact hZ
  | cons X xs ih =>
    exact hasPositiveRealForm_tensor e d (hxs X (List.mem_cons_self ..))
      (ih (fun Y hY ↦ hxs Y (List.mem_cons_of_mem _ hY)))

private theorem symplecticPlaneRealSkew (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : planeDiscreteCarrier) :
    let D := planeDiscreteLieAction k (planeTracelessProjection (A.map (algebraMap ℝ ℂ)))
    planeDiscretePairing k (D u) v + planeDiscretePairing k u (D v) = 0 := by
  let a : ℂ := ((A 0 0 - A 1 1 : ℝ) : ℂ) / 2 -
    Complex.I * ((A 0 1 + A 1 0 : ℝ) : ℂ) / 2
  let c : ℂ := Complex.I * ((A 0 1 - A 1 0 : ℝ) : ℂ) / 2
  have hc : star c = -c := by
    simp [c, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hA : planeTracelessProjection (A.map (algebraMap ℝ ℂ)) =
      a • planeE + star a • planeF + c • planeH := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, c, planeTracelessProjection, planeE, planeF, planeH,
        Complex.conj_ofReal, Complex.conj_I, map_ofNat] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  dsimp only
  rw [hA]
  simp only [map_add, map_smul, planeDiscreteLieAction_E, planeDiscreteLieAction_F,
    planeDiscreteLieAction_H, LinearMap.add_apply, LinearMap.smul_apply,
    planeDiscretePairing_add_left, planeDiscretePairing_add_right,
    planeDiscretePairing_smul_left, planeDiscretePairing_smul_right,
    planeDiscretePairing_E_F, planeDiscretePairing_F_E, planeDiscretePairing_H, star_star, hc]
  ring

private theorem projectedRealMatrix (Y : q) :
    (M n (Yℓ Y).val).val =
      (lemma47SplitLeviProjection (S := ℝ) x Y).val.val.map (algebraMap ℝ ℂ) := by
  have hY : (M n (lemma47SplitRealParabolicTangent x Y).val).val =
      Y.val.val.map (algebraMap ℝ ℂ) := by
    change (M n ((1 : ℂ) ⊗ₜ[ℝ] Y.val)).val = _
    rw [symplecticComplexification_tmul, one_smul]
    rfl
  ext i j
  rw [lemma47OriginalSplitLeviProjection_entry, hY]
  change (if OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x j then
        algebraMap ℝ ℂ (Y.val.val i j) else 0) =
    algebraMap ℝ ℂ (if OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x j then Y.val.val i j else 0)
  split <;> simp

private theorem hasPositiveRealForm_plane (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (i : Fin R) :
    HasPositiveRealForm e d (lemma47SplitInducingPlane e d hd he k hk i) := by
  let F := planeDiscreteInnerCore (k i) (hk i)
  letI : NormedAddCommGroup planeDiscreteCarrier := F.toNormedAddCommGroup
  letI : InnerProductSpace ℂ planeDiscreteCarrier := InnerProductSpace.ofCore F.toCore
  let h := innerₛₗ ℂ (E := planeDiscreteCarrier)
  have hp (u : planeDiscreteCarrier) (hu : u ≠ 0) : 0 < (h u u).re :=
    (re_inner_self_pos (𝕜 := ℂ) («x» := u)).2 hu
  refine ⟨h, ⟨fun u v ↦ F.conj_inner_symm v u⟩, hp, ?_⟩
  intro Y u v
  let f := lemma47PositiveSplitFibreEquiv I e d hd he (.inl i)
  let A := (lemma47SplitLeviProjection (S := ℝ) x Y).val.val.submatrix (fun i ↦ (f i).val) (fun i ↦ (f i).val)
  have hA : lemma47SplitPositiveLieProjection I e d hd he (.inl i) (Yℓ Y) = A.map (algebraMap ℝ ℂ) := by
    ext j k
    exact congrFun (congrFun (projectedRealMatrix e d Y) (f j).val) (f k).val
  let D := planeDiscreteLieAction (k i)
    (planeTracelessProjection (lemma47SplitPositiveLieProjection I e d hd he (.inl i) (Yℓ Y)))
  change planeDiscretePairing (k i) (D u) v + planeDiscretePairing (k i) u (D v) = 0
  dsimp only [D]
  rw [hA]
  exact symplecticPlaneRealSkew (k i) A u v

private theorem hasPositiveRealForm_line (A : ℕ) (i : Fin j ⊕ Fin b) :
    HasPositiveRealForm e d (lemma47SplitInducingLine e d hd he A i) := by
  let h := innerₛₗ ℂ (E := ℂ)
  have hp (u : ℂ) (hu : u ≠ 0) : 0 < (h u u).re :=
    (re_inner_self_pos (𝕜 := ℂ) («x» := u)).2 hu
  have hs : h.IsSymm := ⟨fun u v ↦ inner_conj_symm v u⟩
  refine ⟨h, hs, hp, ?_⟩
  intro Y u v
  have haction : (lemma47SplitInducingLine e d hd he A i).action (Yℓ Y) = 0 := by
    apply LinearMap.ext
    intro u
    let χ := lemma47SplitLineParity I e d hd he (.inr i) (Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i)
    change (pairCharacterTwist χ
      (Representations.trivialCoefficients L (ModuleCat.of ℂ ℂ))).action (Yℓ Y) u = 0
    rw [pairCharacterTwist_action]
    let u₀ : ℂ := u
    change (0 : ℂ) + (0 : ℂ) • u₀ = 0
    simp
  have hz (z : ℂ) : (lemma47SplitInducingLine e d hd he A i).action (Yℓ Y) z = (0 : ℂ) :=
    LinearMap.congr_fun haction z
  exact (congrArg₂ (· + ·) (congrArg (fun a : ℂ ↦ h a v) (hz u))
    (congrArg (h u) (hz v))).trans (by simp)

set_option maxHeartbeats 520000 in
private theorem residualProjection_real (Y : q) :
    ∃ X : LieAlgebra.Symplectic.sp (Fin m) ℝ,
      lemma47SplitResidualOriginalLieProjection I e d hd (Equiv.refl (Fin m)) (Yℓ Y) =
        (1 : ℂ) ⊗ₜ[ℝ] X := by
  let f := lemma47ZeroSplitFibreEquiv I e d hd
  let D := (lemma47SplitLeviProjection (S := ℝ) x Y).val.val.submatrix
    (fun i ↦ (f i).val) (fun i ↦ (f i).val)
  let g := lemma47SplitResidualOriginalLieProjection I e d hd (Equiv.refl (Fin m))
  have hD : (M m (g (Yℓ Y))).val = D.map (algebraMap ℝ ℂ) := by
    dsimp only [g, lemma47SplitResidualOriginalLieProjection, LieHom.comp_apply]
    change (M m ((M m).symm _)).val = _
    rw [LieEquiv.apply_symm_apply]
    have hentry (i j : Fin m ⊕ Fin m) :
        (M n (Yℓ Y).val).val (f i).val (f j).val = (D.map (algebraMap ℝ ℂ)) i j :=
      congrFun (congrFun (projectedRealMatrix e d Y) (f i).val) (f j).val
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact hentry (.inl i) (.inl j)
    · exact hentry (.inl i) (.inr j)
    · exact hentry (.inr i) (.inl j)
    · exact hentry (.inr i) (.inr j)
  have hsym : D ∈ LieAlgebra.Symplectic.sp (Fin m) ℝ := by
    have hC := (M m (g (Yℓ Y))).property
    rw [hD] at hC
    rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule] at hC ⊢
    have hInj : Function.Injective (fun H : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ ↦
        H.map (algebraMap ℝ ℂ)) := Matrix.map_injective Complex.ofReal_injective
    apply hInj
    change (D.map (algebraMap ℝ ℂ)).transpose * Matrix.J (Fin m) ℂ =
      Matrix.J (Fin m) ℂ * (-(D.map (algebraMap ℝ ℂ))) at hC
    simpa only [Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_neg (algebraMap ℝ ℂ) (map_neg (algebraMap ℝ ℂ)), Matrix.map_J] using hC
  let X : LieAlgebra.Symplectic.sp (Fin m) ℝ := ⟨D, hsym⟩
  have hX : g (Yℓ Y) = (1 : ℂ) ⊗ₜ[ℝ] X := by
    apply (M m).injective
    apply Subtype.ext
    change (M m (g (Yℓ Y))).val = (M m ((1 : ℂ) ⊗ₜ[ℝ] X)).val
    rw [hD, symplecticComplexification_tmul, one_smul] <;> rfl
  exact ⟨X,hX⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1050000 in
private theorem hasPositiveRealForm_residual
    (H : HC.{0} (splitSymplecticPresentation m).pair)
    (hH : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H) :
    HasPositiveRealForm e d (lemma47SplitResidualModule I e d hd he (Equiv.refl (Fin m))
      (ABPTV.inCoordinates (splitSymplecticPresentation m) H)) := by
  obtain ⟨h, hp⟩ := hH
  refine ⟨h.toForm, h.property.1, hp, ?_⟩
  intro Y u v
  let g := lemma47SplitResidualOriginalLieProjection I e d hd (Equiv.refl (Fin m))
  obtain ⟨X,hX⟩ := residualProjection_real e d hd Y
  change g (Yℓ Y) = (1 : ℂ) ⊗ₜ[ℝ] X at hX
  change h.toForm (H.obj.lieAction (g (Yℓ Y)) u) v + h.toForm u (H.obj.lieAction (g (Yℓ Y)) v) = 0
  rw [hX]
  exact h.property.2.2 X u v

set_option maxRecDepth 2400 in
set_option maxHeartbeats 950000 in
/-- The coefficient of the prescribed enlarged datum has the tensor
product of the discrete-series forms and the one-dimensional forms. -/
theorem exists_lemma47SplitInducingCoefficient_positiveRealForm
    (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H) :
    let Z := lemma47SplitInducingCoefficient e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∃ h : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ, h.IsSymm ∧
      (∀ v ≠ 0, 0 < (h v v).re) ∧
      ∀ (Y : q) v w, h (Z.action (Yℓ Y) v) w + h v (Z.action (Yℓ Y) w) = 0 := by
  change HasPositiveRealForm e d (lemma47SplitInducingCoefficient e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H))
  unfold lemma47SplitInducingCoefficient
  apply hasPositiveRealForm_fold e d
  · apply hasPositiveRealForm_fold e d
    · apply hasPositiveRealForm_fold e d
      · exact hasPositiveRealForm_residual e d hd he H hH
      · intro Z hZ
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hZ
        exact hasPositiveRealForm_line e d hd he A (.inr i)
    · intro Z hZ
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hZ
      exact hasPositiveRealForm_line e d hd he A (.inl i)
  · intro Z hZ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hZ
    exact hasPositiveRealForm_plane e d hd he k hk i

end ClassicalFPP.SectionFour
