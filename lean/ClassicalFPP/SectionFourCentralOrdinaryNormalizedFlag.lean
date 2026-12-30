import ClassicalFPP.SectionFourCentralOrdinaryQuarterTurns
import ClassicalFPP.SectionFourOrdinaryFlagGradedBlocks
import ClassicalFPP.SectionFourOrdinaryOppositeTransport
import ClassicalFPP.SectionFourCentralOrdinarySplitProjection
import ClassicalFPP.SectionFourCentralCommonRootCoordinates
import ClassicalFPP.RootGradingTransportComplex
import ClassicalFPP.SectionFourOrdinaryFactorExponents
import ClassicalFPP.SectionFourOrdinaryFlagComparison
import Mathlib.RingTheory.Flat.Basic
import ClassicalFPP.SectionFourCentralLinearLeviCoordinates
import ClassicalFPP.SectionFourPlaneInverseTranspose
import ClassicalFPP.OrdinaryDiscretePlaneTensorForm

/-! Stability of the common Cartan and the two actual Levis under the
compact change to nonnegative split coordinates. -/

noncomputable section

set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 600000

open CategoryTheory Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

open OrdinaryInduction.SRV RationalComodule

section FlagTransport

open WithConv

variable {A₀ B O T g₀ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing O] [HopfAlgebra ℂ O] [CommRing T] [HopfAlgebra ℂ T]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} {C : BottomLayerCartan D Q}
  {α : Module.Dual ℂ D.h} {G : CartanGeometry Q D C α}

local notation "g" => ℂ ⊗[ℝ] g₀

variable {J : InductionGeometry G O T} (F : OrdinaryFlagConjugacy J)
local notation "outer" => J.data.outer
local notation "inner" => J.data.inner
local notation "d₁" => nonnegativeRootSubalgebra G.cartan (F.onCartan J.ordinaryGrading)
local notation "p₁" => LieSubalgebra.comap Q.l.incl d₁

/-- Both quotient maps are carried by the same change of flag. -/
def QuarterTurnQuotients (F : OrdinaryFlagConjugacy J)
    (Z : Representations.{0} J.leviPair) (γ : Representations.{0} J.cartanPair)
    (ν : Module.Dual ℂ G.splitSpace)
    : Prop :=
  ∀ ⦃X : Representations.{0} P.pairCoordinates⦄ ⦃Y : Representations.{0} Q.leviPair⦄
    (q₀ : J.data.ordinaryFrom Z ν ⟶ X) (q₁ : J.data.innerPrincipal γ ν ⟶ Y),
    Function.Surjective (Representations.linearMap q₀) →
    Function.Surjective (Representations.linearMap q₁) →
    ∃ (E₀ : J.data.ordinaryFrom Z ν ≅ F.geometry.data.ordinaryFrom Z (F.parameter ν))
      (E₁ : J.data.innerPrincipal γ ν ≅ F.geometry.data.innerPrincipal γ (F.parameter ν))
      (Q₀ : F.geometry.data.ordinaryFrom Z (F.parameter ν) ⟶ X)
      (Q₁ : F.geometry.data.innerPrincipal γ (F.parameter ν) ⟶ Y),
      E₀.hom ≫ Q₀ = q₀ ∧ E₁.hom ≫ Q₁ = q₁ ∧
        Function.Surjective (Representations.linearMap Q₀) ∧
        Function.Surjective (Representations.linearMap Q₁)

private theorem commute_image_inverse {U V : Type} [Group U] [Group V]
    (f : U →* V) (u : U) (v : V) (h : Commute (f u) v) : Commute (f u⁻¹) v := by
  rw [map_inv]
  exact h.inv_left

private theorem commute_coordinate_inverse {A R : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing R] [HopfAlgebra ℂ R]
    (k : WithConv (A →ₐ[ℂ] ℂ)) (r : A →ₐ[ℂ] R)
    (h : Commute (toConv ((Algebra.ofId ℂ R).comp k.ofConv)) (toConv r)) :
    Commute (toConv ((Algebra.ofId ℂ R).comp k⁻¹.ofConv)) (toConv r) :=
  commute_image_inverse (AlgHom.mapValue (R := ℂ) (H := A) (A := ℂ) (B := R) (Algebra.ofId ℂ R)) k (toConv r) h

set_option maxHeartbeats 900000 in
private theorem quarterTurn_quotients_of_conjugacy
    (Z : Representations.{0} J.leviPair) (γ : Representations.{0} J.cartanPair)
    (ν : Module.Dual ℂ G.splitSpace)
    (k₀ : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (k₁ : WithConv (B →ₐ[ℂ] ℂ))
    (hk₀ : Commute (toConv ((Algebra.ofId ℂ O).comp k₀.ofConv))
      (toConv (outer).parabolicData.compact.coordinate.toAlgHom))
    (hk₁ : Commute (toConv ((Algebra.ofId ℂ T).comp k₁.ofConv))
      (toConv (inner).parabolicData.compact.coordinate.toAlgHom))
    (ha₀ : ∀ x : d₁, atPoint k₀⁻¹.ofConv P.pairCoordinates.adjoint (x : g) = (F.outerChange x : g))
    (ha₁ : ∀ x : p₁, atPoint k₁⁻¹.ofConv Q.leviPair.adjoint (x : Q.l) = (F.innerChange x : Q.l))
    (U : Z.V ≃ₗ[ℂ] Z.V)
    (hUZ : Z.coact.comp U.toLinearMap = (U.toLinearMap.rTensor O).comp Z.coact)
    (hUL : ∀ x z, U (Z.action x z) = Z.action (F.inOrdinaryLevi x) (U z))
    (hγ : OrdinaryInduction.IsFineAt γ (G.lambda - G.rhoU))
    (hγweight : ∀ x, (G.lambda - G.rhoU) (F.onCartan x) = (G.lambda - G.rhoU) x) :
    QuarterTurnQuotients F Z γ ν :=
  fun ⦃X⦄ ⦃Y⦄ q₀ q₁ h₀ h₁ ↦
    OrdinaryFlagConjugacy.transportPrescribedQuotients (J := J) F Z γ ν
      (X := X) (Y := Y) q₀ h₀ q₁ h₁ k₀⁻¹ k₁⁻¹
      (commute_coordinate_inverse k₀ (outer).parabolicData.compact.coordinate.toAlgHom hk₀)
      (commute_coordinate_inverse k₁ (inner).parabolicData.compact.coordinate.toAlgHom hk₁)
      ha₀ ha₁ U hUZ hUL hγ hγweight

end FlagTransport

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "Q" => originalContentParabolic n μ hμ (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "A" => centralRealSplitCoordinates s hs
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : IsKilling ℝ g₀ := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

private theorem map_elementCentralizer (F : g ≃ₗ⁅ℂ⁆ g) (x : g) :
    (elementCentralizer x).map F.toLieHom = elementCentralizer (F x) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change ⁅F x, F z⁆ = 0
    change ⁅x, z⁆ = 0 at hz
    rw [← F.map_lie, hz, map_zero]
  · intro hy
    refine ⟨F.symm y, ?_, F.apply_symm_apply y⟩
    change ⁅x, F.symm y⁆ = 0
    change ⁅F x, y⁆ = 0 at hy
    apply F.injective
    change F ⁅x, F.symm y⁆ = F 0
    rwa [F.map_lie, F.apply_symm_apply, map_zero]

private theorem realSplit_centralizer_eq_of_blocks (x y : centralSplitFunctions s hs)
    (h : ∀ i j, w x.val i = w x.val j ↔ w (y).val i = w (y).val j) :
    elementCentralizer ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x) =
      elementCentralizer ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs y) := by
  let e := A
  have hMatrix (d : centralSplitFunctions s hs) :
      (e ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val =
        Matrix.diagonal (fun i ↦ (w d.val i : ℂ)) := by
    rw [centralRealSplitCoordinates_split]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [OrdinaryInduction.splitDiagonalWeights, Matrix.fromBlocks, hij]
  have hmem (d : centralSplitFunctions s hs) (z : g) :
      z ∈ elementCentralizer ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) ↔
        ∀ i j, w d.val i ≠ w d.val j → (e z).val i j = 0 := by
    let U : g := (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d
    let matrixOf (v : LieAlgebra.Symplectic.sp (Fin n) ℂ) := v.val
    have hbr : (e ⁅U, z⁆).val = (e U).val * (e z).val - (e z).val * (e U).val :=
      congrArg matrixOf (e.map_lie U z)
    have hzero : (e (0 : g)).val = 0 := congrArg matrixOf e.toLieHom.map_zero
    have hcomm : ⁅U, z⁆ = 0 ↔ (e U).val * (e z).val - (e z).val * (e U).val = 0 := by
      constructor
      · intro hz
        exact hbr.symm.trans ((congrArg (fun v : g ↦ (e v).val) hz).trans hzero)
      · intro hz
        apply e.injective
        exact Subtype.ext (hbr.trans (hz.trans hzero.symm))
    have hdiag : (e U).val = Matrix.diagonal (fun i ↦ (w d.val i : ℂ)) := hMatrix d
    change ⁅U, z⁆ = 0 ↔ _
    rw [hcomm, hdiag]
    constructor
    · intro he i j hij
      have hz := congrArg (fun m : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ m i j) he
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hz
      have hz' : ((w d.val i : ℂ) - (w d.val j : ℂ)) * (e z).val i j = 0 := by
        linear_combination hz
      exact (mul_eq_zero.mp hz').resolve_left
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne hij))
    · intro he
      ext i j
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
      by_cases hij : w d.val i = w d.val j
      · rw [hij, mul_comm ((e z).val i j)]
        exact sub_self _
      · rw [he i j hij, mul_zero, zero_mul, sub_zero]
  ext z
  rw [hmem, hmem]
  constructor
  · intro f i j hij
    exact f i j (fun he ↦ hij ((h i j).mp he))
  · intro f i j hij
    exact f i j (fun he ↦ hij ((h i j).mpr he))

private theorem split_abs_blocks (u v : Fin n → ℝ)
    (hu : ∀ p q, w u p = w u q ↔ centralRegularSplitSameBlock s hs p q)
    (hv : ∀ i, v i = |u i|) (p q : Fin n ⊕ Fin n) :
    w v p = w v q ↔ centralRegularSplitSameBlock s hs p q := by
  have hne (i k : Fin n) : u i ≠ -u k := fun h ↦ (hu (.inl i) (.inr k)).mp h
  have hsep (i k : Fin n) : v i ≠ -v k := by
    rw [hv, hv]
    have hi : u i ≠ 0 := fun h ↦ hne i i (by rw [h, neg_zero])
    exact ne_of_gt ((neg_nonpos.mpr (abs_nonneg _)).trans_lt (abs_pos.mpr hi))
  have heq (i k : Fin n) : v i = v k ↔ centralSplitAxis s hs i = centralSplitAxis s hs k := by
    rw [hv, hv, abs_eq_abs, or_iff_left (hne i k)]
    exact hu (.inl i) (.inl k)
  rcases p with i | i <;> rcases q with k | k
  · exact heq i k
  · exact iff_false_intro (hsep i k)
  · exact iff_false_intro (hsep k i).symm
  · exact neg_inj.trans (heq i k)

theorem centralOrdinaryPositiveGrade_blocks
    (J : InductionGeometry (G) (O) (T)) (x : centralSplitFunctions s hs)
    (hgrade : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (p q : Fin n ⊕ Fin n) :
    w (centralOrdinaryQuarterTurns_realSplit hs x x).val p = w (centralOrdinaryQuarterTurns_realSplit hs x x).val q ↔ centralRegularSplitSameBlock s hs p q :=
  split_abs_blocks hs x.val (centralOrdinaryQuarterTurns_realSplit hs x x).val
    (centralOrdinaryGrading_signed_eq_iff hs hpos μ hμ hlen hform J x hgrade)
    (centralOrdinaryQuarterTurns_realSplit_grade hs x) p q

private theorem quarterTurn_apply_split (x d : centralSplitFunctions s hs) :
    centralOrdinaryQuarterTurns_lieEquiv hs x ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) =
      (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs (centralOrdinaryQuarterTurns_realSplit hs x d) := by
  rw [centralOrdinaryQuarterTurns_lieEquiv, atPointLieEquiv_apply]
  exact centralOrdinaryQuarterTurns_adjoint_split hs x d

/-- The chosen quarter turn preserves the specified ordinary Levi
inside the original symplectic Lie algebra. -/
theorem centralOrdinaryQuarterTurns_maps_ordinaryLevi
    (J : InductionGeometry (G) (O) (T)) (x : centralSplitFunctions s hs)
    (hgrade : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x) :
    (G).levi.map (centralOrdinaryQuarterTurns_lieEquiv hs x).toLieHom = (G).levi := by
  rw [← J.ordinaryGrading_levi, map_elementCentralizer, hgrade, quarterTurn_apply_split]
  apply realSplit_centralizer_eq_of_blocks hs
  intro p q
  exact (centralOrdinaryPositiveGrade_blocks hs hpos μ hμ hlen hform J x hgrade p q).trans
    (centralOrdinaryGrading_signed_eq_iff hs hpos μ hμ hlen hform J x hgrade p q).symm

variable (J : InductionGeometry
    (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform)
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ)) (x : centralSplitFunctions s hs)
  (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)

local notation "e" => centralOrdinaryQuarterTurns_lieEquiv hs x
local notation "y" => centralOrdinaryQuarterTurns_realSplit hs x x

theorem centralOrdinaryQuarterTurns_maps_fineLevi : (Q).l.map (e).toLieHom = (Q).l := by
  have h : (Q).l = elementCentralizer (originalNativeParameterElement n (signedContent μ)) := by
    ext z
    exact (originalNativeParameterElement_centralizer n (signedContent μ) z).symm
  rw [h, map_elementCentralizer, centralOrdinaryQuarterTurns_fixes_content]

private theorem map_inf_of_lieEquiv (a : g ≃ₗ⁅ℂ⁆ g) (S₁ S₂ : LieSubalgebra ℂ g) :
    (S₁ ⊓ S₂).map a.toLieHom = S₁.map a.toLieHom ⊓ S₂.map a.toLieHom := by
  ext z
  constructor
  · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, ⟨u, hv, rfl⟩⟩
  · rintro ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩
    have he : u = v := a.injective (hu'.trans hv'.symm)
    exact ⟨u, ⟨hu, he.symm ▸ hv⟩, hu'⟩

private theorem map_comap_of_lieEquiv {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing M] [LieAlgebra ℂ M] (a : L ≃ₗ⁅ℂ⁆ M) (S : LieSubalgebra ℂ M) :
    (S.comap a.toLieHom).map a.toLieHom = S := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hz
    refine ⟨a.symm z, ?_, a.apply_symm_apply z⟩
    change a (a.symm z) ∈ S
    rwa [a.apply_symm_apply]

theorem centralOrdinaryQuarterTurns_maps_commonCartan (hL : (G).levi.map (e).toLieHom = (G).levi) :
    (G).cartan.map (e).toLieHom = (G).cartan := by
  rw [(G).cartan_eq, map_inf_of_lieEquiv,
    centralOrdinaryQuarterTurns_maps_fineLevi hs hpos μ hμ hlen hform x, hL]

section Transport

set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData

local notation "P" => originalSymplecticCartanPair n
local notation "k" => centralOrdinaryQuarterTurns_point hs x
local notation "I" => centralOriginalInductionGeometry s hs hpos μ hμ hlen hform
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)

private theorem quarterTurn_theta (z : g) :
    e (complexificationLieEquiv (P).theta z) = complexificationLieEquiv (P).theta (e z) := by
  rw [← originalCartanCompactPoint_adjoint, ← originalCartanCompactPoint_adjoint]
  simp only [centralOrdinaryQuarterTurns_lieEquiv, atPointLieEquiv_apply]
  rw [← atPoint_convMul, ← atPoint_convMul, originalCartanCompactPoint_central n k]

private theorem quarterTurn_cartan_theta (hm : (G).cartan.map (e).toLieHom = (G).cartan)
    (H : (G).cartan) :
    ((e).ofSubalgebras (G).cartan (G).cartan hm) ((G).thetaCartan H) =
      (G).thetaCartan (((e).ofSubalgebras (G).cartan (G).cartan hm) H) := by
  apply Subtype.ext
  simpa only [LieEquiv.ofSubalgebras_apply, (G).theta_include] using quarterTurn_theta hs x H.val

private def quarterTurn_split (hm : (G).cartan.map (e).toLieHom = (G).cartan) :
    (G).splitSpace ≃ₗ[ℂ] (G).splitSpace := by
  let a := (e).ofSubalgebras (G).cartan (G).cartan hm
  have ha (H : (G).cartan) : a ((G).thetaCartan H) = (G).thetaCartan (a H) :=
    quarterTurn_cartan_theta hs hpos μ hμ hlen hform x hm H
  have hs' (H : (G).splitSpace) : a H.val ∈ (G).splitSpace := by
    have hH : (G).thetaCartan H.val = (-1 : ℂ) • H.val :=
      Module.End.mem_eigenspace_iff.mp H.property
    exact Module.End.mem_eigenspace_iff.mpr
      ((ha H.val).symm.trans ((congrArg a hH).trans (map_smul a (-1 : ℂ) H.val)))
  have ht (H : (G).splitSpace) : a.symm H.val ∈ (G).splitSpace := by
    have hH : (G).thetaCartan H.val = (-1 : ℂ) • H.val :=
      Module.End.mem_eigenspace_iff.mp H.property
    apply Module.End.mem_eigenspace_iff.mpr
    change (G).thetaCartan (a.symm H.val) = (-1 : ℂ) • a.symm H.val
    apply a.injective
    change a ((G).thetaCartan (a.symm H.val)) = a ((-1 : ℂ) • a.symm H.val)
    rw [ha, map_smul, a.apply_symm_apply, hH]
  exact
    { toFun := fun H ↦ ⟨a H.val, hs' H⟩
      invFun := fun H ↦ ⟨a.symm H.val, ht H⟩
      left_inv := fun H ↦ Subtype.ext (a.symm_apply_apply H.val)
      right_inv := fun H ↦ Subtype.ext (a.apply_symm_apply H.val)
      map_add' := fun H H' ↦ Subtype.ext (map_add a H.val H'.val)
      map_smul' := fun c H ↦ Subtype.ext (map_smul a c H.val) }

private theorem orthogonalProjection_intertwines
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (K : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (i : W →ₗ[ℂ] V) (p : V →ₗ[ℂ] W)
    (F : V → V) (S : W ≃ₗ[ℂ] W)
    (hK : ∀ v u, K (F v) (F u) = K v u) (hi : ∀ u, i (S u) = F (i u))
    (hp : ∀ v u, K v (i u) = K (i (p v)) (i u))
    (hne : ∀ u, (∀ t, K (i u) (i t) = 0) → u = 0) (v : V) :
    p (F v) = S (p v) := by
  apply sub_eq_zero.mp
  apply hne
  intro t
  obtain ⟨u, rfl⟩ := S.surjective t
  rw [map_sub, map_sub, LinearMap.sub_apply, ← hp (F v) (S u),
    hi u, hi (p v), hK, hK, hp v u, sub_self]

private theorem quarterTurn_projection (hm : (G).cartan.map (e).toLieHom = (G).cartan) (z : g) :
    J.splitProjection (e z) = quarterTurn_split hs hpos μ hμ hlen hform x hm (J.splitProjection z) := by
  refine orthogonalProjection_intertwines (killingForm ℂ g) (G).splitInclusion J.splitProjection
    (e) (quarterTurn_split hs hpos μ hμ hlen hform x hm) (killingForm_of_equiv_apply (e))
    (fun _ ↦ rfl) J.splitProjection_orthogonal ?_ z
  intro H hH
  have hp : centralOriginalSplitProjection s hs hpos μ hμ hlen hform ((G).splitInclusion H) = H :=
    Subtype.ext ((centralOriginalSplitProjection_cartan s hs hpos μ hμ hlen hform H.val).trans
      (congrArg Subtype.val ((G).splitPart_id H)))
  exact hp.symm.trans
    (centralOriginalSplitProjection_eq_zero_of_killing s hs hpos μ hμ hlen hform _ hH)

private theorem quarterTurn_fine_adjoint (hQ : (Q).l.map (e).toLieHom = (Q).l)
    (q : WithConv (B →ₐ[ℂ] ℂ)) (hq : q.ofConv.comp (Q).restriction.toAlgHom = (k).ofConv)
    (z : (Q).l) :
    atPoint q.ofConv (Q).leviPair.adjoint z = ((e).ofSubalgebras (Q).l (Q).l hQ) z := by
  apply Subtype.ext
  change ((Q).l.incl.toLinearMap (atPoint q.ofConv (Q).leviPair.adjoint z)) = e z.val
  refine (atPoint_natural q.ofConv (Q).l.incl.toLinearMap (Q).levi_adjoint z).symm.trans ?_
  change atPoint q.ofConv (Q).ambientPair.adjoint z.val = e z.val
  rw [(Q).ambient_atPoint_restriction, hq]
  exact (atPointLieEquiv_apply (k).ofConv (P).pairCoordinates.adjoint (P).preservesBracket z.val).symm

private theorem quarterTurn_cartan_tangent
    (out : FixedInducingCompact J.data.outer.parabolicData.compact (e))
    (hm : (G).cartan.map (e).toLieHom = (G).cartan) (t : AlgebraicGroupLieAlgebra ℂ T) :
    ((e).ofSubalgebras (G).cartan (G).cartan hm) (J.cartanPair.inclusion t) = J.cartanPair.inclusion t := by
  let t₀ := J.data.cartan.compact.tangent t
  have h : (G).cartan.incl (J.cartanPair.inclusion t) =
      J.data.outer.parabolicData.ambientPair.inclusion t₀ :=
    (DFunLike.congr_fun J.cartan_inclusion t).trans
      (DFunLike.congr_fun J.data.outer.parabolicData.compact.inclusion_eq t₀).symm
  exact Subtype.ext ((congrArg (e) h).trans ((out.inclusion t₀).trans h.symm))

private theorem restriction_coordinate_tangent {C D L : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [LieRing L] [LieAlgebra ℂ L] {K : GKCoordinates C L} [K.Presentation] {R : GKCoordinates D L} [R.Presentation]
    (r : GKCoordinates.CompactRestriction K R) :
    coordinateTangentMap r.coordinate = r.tangent := by
  apply LieHom.ext
  intro t
  apply tangentFunctional_injective
  exact (coordinateTangentMap_functional r.coordinate t).trans (r.tangent_eq t)

private theorem restriction_adjoint_of_point {C D V : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [LieRing V] [LieAlgebra ℂ V] {K : GKCoordinates C V} [K.Presentation] {L : GKCoordinates D V} [L.Presentation]
    (r : GKCoordinates.CompactRestriction K L) (a : V ≃ₗ⁅ℂ⁆ V)
    (q : WithConv (C →ₐ[ℂ] ℂ))
    (hq : Commute (WithConv.toConv ((Algebra.ofId ℂ D).comp q.ofConv))
      (WithConv.toConv r.coordinate.toAlgHom))
    (ha : ∀ z, atPoint q.ofConv K.adjoint z = a z) :
    (a.toLinearEquiv.toLinearMap.rTensor D).comp L.adjoint.coact =
      L.adjoint.coact.comp a.toLinearEquiv.toLinearMap := by
  have he : atPoint q.ofConv K.adjoint = a.toLinearEquiv.toLinearMap := LinearMap.ext ha
  rw [← he, r.adjoint_eq]
  apply LinearMap.ext
  intro z
  exact (LinearMap.congr_fun
    (LinearMap.rTensor_comp_lTensor V (atPoint q.ofConv K.adjoint)
      r.coordinate.toCoalgHom.toLinearMap) (K.adjoint.coact z)).trans
    (restrictedPoint_colinear r.coordinate q hq K.adjoint z).symm

include hx in
/-- The quarter turns transport the two actual parabolics and the
Killing-orthogonal split projection with the same compact restrictions. -/
def centralOrdinaryQuarterTurns_flagConjugacy
    (hJ : (I).SameCompactRestrictions J) :
    OrdinaryFlagConjugacy J := by
  let hL := centralOrdinaryQuarterTurns_maps_ordinaryLevi hs hpos μ hμ hlen hform J x hx
  let hQ := centralOrdinaryQuarterTurns_maps_fineLevi hs hpos μ hμ hlen hform x
  let hC := centralOrdinaryQuarterTurns_maps_commonCartan hs hpos μ hμ hlen hform x hL
  let a := (e).ofSubalgebras (G).cartan (G).cartan hC
  let l := (e).ofSubalgebras (G).levi (G).levi hL
  let f := (e).ofSubalgebras (Q).l (Q).l hQ
  let out := centralOrdinaryQuarterTurns_outer_compact hs x J.data.outer.parabolicData.compact hJ.2.2.1
  have hg : (a J.ordinaryGrading : g) = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs y := by
    change e J.ordinaryGrading.val = _
    rw [hx]
    exact quarterTurn_apply_split hs x x
  have hpp := nonnegativeRootSubalgebra_comap_of_complex_lieEquiv e (G).cartan (G).cartan hC J.ordinaryGrading
  have hposp := positiveRootSubalgebra_comap_of_complex_lieEquiv e (G).cartan (G).cartan hC J.ordinaryGrading
  have hct := quarterTurn_cartan_tangent hs hpos μ hμ hlen hform J x out hC
  have hin : FixedInducingCompact J.data.inner.parabolicData.compact f := by
    obtain ⟨q, hq, _⟩ := centralOrdinaryQuarterTurns_inner_point hs x hpos μ hμ hlen hform J hJ
    have hc := centralOrdinaryQuarterTurns_commutes_inner_coordinate hs x hpos μ hμ hlen hform J hJ q hq
    refine ⟨?_, restriction_adjoint_of_point J.data.inner.parabolicData.compact f q hc
      (quarterTurn_fine_adjoint hs hpos μ hμ hlen hform x hQ q hq)⟩
    intro t
    have hi (D : AlgebraicGroupLieAlgebra ℂ B) :
        (Q).l.incl ((Q).leviPair.inclusion D) =
          (P).inclusion (coordinateTangentMap (Q).restriction D) := by
      have ht := DFunLike.congr_fun (restriction_coordinate_tangent (Q).compactPairRestriction) D
      exact (DFunLike.congr_fun (Q).levi_inclusion D).trans
        ((DFunLike.congr_fun (Q).ambient_inclusion D).trans (congrArg (P).inclusion ht.symm))
    have htan := compactSquare_transport_inclusion (P).pairCoordinates (Q).leviPair
      (Q).restriction (Q).l.incl hi J.data.outer.parabolicData.compact
      J.data.inner.parabolicData.compact J.data.cartan.compact.coordinate J.compact_maps.symm t
    exact Subtype.ext ((congrArg (e) htan).trans ((out.inclusion _).trans htan.symm))
  refine
    { ambient := e
      inFineLevi := f
      inOrdinaryLevi := l
      onCartan := a
      onSplit := quarterTurn_split hs hpos μ hμ hlen hform x hC
      fine_apply := fun _ ↦ rfl
      levi_apply := fun _ ↦ rfl
      cartan_apply := fun _ ↦ rfl
      split_projection := quarterTurn_projection hs hpos μ hμ hlen hform J x hC
      real_grade := ⟨centralRealSplitLinear s hs y, hg⟩
      theta_grade := ?_
      levi_grade := ?_
      roots_real := ?_
      outer_map := ?_
      inner_map := ?_
      positive_map := ?_
      outer_compact := out
      inner_compact := hin
      levi_inclusion := ?_
      levi_adjoint := ?_
      cartan_inclusion := hct
      cartan_adjoint := ?_ }
  · exact (quarterTurn_cartan_theta hs hpos μ hμ hlen hform x hC J.ordinaryGrading).symm.trans
      ((congrArg a J.ordinaryGrading_noncompact).trans (map_neg a _))
  · change elementCentralizer (e J.ordinaryGrading.val) = (G).levi
    rw [← map_elementCentralizer, J.ordinaryGrading_levi, hL]
  · intro β
    obtain ⟨E, hE, _⟩ := exists_rootEquiv_with_weights (G).cartan (G).cartan e hC
    obtain ⟨α, rfl⟩ := E.surjective β
    exact (congrArg Complex.im (hE α J.ordinaryGrading)).trans (J.ordinaryGrading_roots_real α)
  · rw [J.outer_parabolic, hpp, map_comap_of_lieEquiv]
  · rw [J.inner_parabolic, J.outer_parabolic, hpp]
    change (((nonnegativeRootSubalgebra (G).cartan (a J.ordinaryGrading)).comap (Q).l.incl).comap
      f.toLieHom).map f.toLieHom = _
    rw [map_comap_of_lieEquiv]
  · rw [hposp, map_comap_of_lieEquiv]
  · intro t
    have ht := DFunLike.congr_fun J.levi_inclusion t
    exact Subtype.ext ((congrArg (e) ht).trans ((out.inclusion t).trans ht.symm))
  · let i := (G).levi.incl.toLinearMap
    let u := l.toLinearEquiv.toLinearMap
    let v := (e).toLinearEquiv.toLinearMap
    apply LinearMap.ext
    intro z
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := O) i Subtype.val_injective
    change i.rTensor O (u.rTensor O (J.leviPair.adjoint.coact z)) =
      i.rTensor O (J.leviPair.adjoint.coact (u z))
    rw [← LinearMap.rTensor_comp_apply, show i.comp u = v.comp i from rfl,
      LinearMap.rTensor_comp_apply]
    exact (congrArg (v.rTensor O) (LinearMap.congr_fun J.levi_adjoint z)).trans
      ((LinearMap.congr_fun out.adjoint (i z)).trans (LinearMap.congr_fun J.levi_adjoint (u z)).symm)
  · apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, J.cartan_adjoint_trivial, LinearMap.rTensor_tmul]

private theorem coroot_of_cartan_isometry
    {V : Type*} [LieRing V] [LieAlgebra ℂ V] [FiniteDimensional ℂ V] [IsKilling ℂ V]
    (a : LieSubalgebra ℂ V) [a.IsCartanSubalgebra]
    (c : V ≃ₗ⁅ℂ⁆ V) (t : a ≃ₗ⁅ℂ⁆ a) (ht : ∀ H : a, (t H).val = c H.val)
    (α β : a.root) (hw : ∀ H : a, β.1 (t H) = α.1 H) :
    t ((IsKilling.rootSystem a).coroot α) = (IsKilling.rootSystem a).coroot β := by
  let D := IsKilling.cartanEquivDual (K := ℂ) (L := V) a
  have hd : t (D.symm α.1) = D.symm β.1 := by
    apply D.injective
    rw [D.apply_symm_apply]
    apply LinearMap.ext
    intro H
    obtain ⟨H, rfl⟩ := t.surjective H
    change killingForm ℂ V (t (D.symm α.1)).val (t H).val = β.1 (t H)
    rw [ht, ht, killingForm_of_equiv_apply, hw]
    exact LinearMap.congr_fun (D.apply_symm_apply α.1) H
  change t ((2 : ℕ) • (α.1 (D.symm α.1))⁻¹ • D.symm α.1) =
    (2 : ℕ) • (β.1 (D.symm β.1))⁻¹ • D.symm β.1
  rw [map_nsmul t 2, map_smul t, ← hd, hw]

/-- Covariance of the coroots and of the split projection preserves the
closed Langlands chamber, including zero exponents. -/
theorem centralOrdinaryQuarterTurns_dominant
    (hJ : (I).SameCompactRestrictions J)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν) :
    let F := centralOrdinaryQuarterTurns_flagConjugacy hs hpos μ hμ hlen hform J x hx hJ
    F.geometry.IsDominant (F.parameter ν) := by
  let F := centralOrdinaryQuarterTurns_flagConjugacy hs hpos μ hμ hlen hform J x hx hJ
  let hC := centralOrdinaryQuarterTurns_maps_commonCartan hs hpos μ hμ hlen hform x
    (centralOrdinaryQuarterTurns_maps_ordinaryLevi hs hpos μ hμ hlen hform J x hx)
  obtain ⟨R, hR, _⟩ := exists_rootEquiv_with_weights (G).cartan (G).cartan e hC
  change F.geometry.IsDominant (F.parameter ν)
  intro β hβ
  obtain ⟨α, rfl⟩ := R.surjective β
  have hw (H : (G).cartan) : (R α).1 (F.onCartan H) = α.1 H := hR α H
  change 0 < ((R α).1 (F.onCartan J.ordinaryGrading)).re at hβ
  rw [hw] at hβ
  have hc := coroot_of_cartan_isometry (G).cartan F.ambient F.onCartan F.cartan_apply α (R α) hw
  change 0 ≤ (ν (F.onSplit.symm (J.splitProjection
    ((IsKilling.rootSystem (G).cartan).coroot (R α) : g)))).re
  rw [← hc, F.cartan_apply, F.split_projection, F.onSplit.symm_apply_apply]
  exact hν α hβ

private theorem quarterTurn_split_real (hm : (G).cartan.map (e).toLieHom = (G).cartan)
    (d : centralSplitFunctions s hs) :
    quarterTurn_split hs hpos μ hμ hlen hform x hm
      (centralOriginalRealSplitElement s hs hpos μ hμ hlen hform d) =
    centralOriginalRealSplitElement s hs hpos μ hμ hlen hform
      (centralOrdinaryQuarterTurns_realSplit hs x d) := by
  apply Subtype.ext
  apply Subtype.ext
  exact quarterTurn_apply_split hs x d

theorem centralOrdinaryQuarterTurns_parameter_coordinate
    (hJ : (I).SameCompactRestrictions J)
    (ν : Module.Dual ℂ (G).splitSpace) (q : Fin (n - s)) :
    let F := centralOrdinaryQuarterTurns_flagConjugacy hs hpos μ hμ hlen hform J x hx hJ
    centralSignSplitCoordinate hs hpos μ hμ hlen hform (F.parameter ν) q =
    centralSignSplitCoordinate hs hpos μ hμ hlen hform
      (centralOrdinaryPositiveParameter hs hpos μ hμ hlen hform x ν) q := by
  let F := centralOrdinaryQuarterTurns_flagConjugacy hs hpos μ hμ hlen hform J x hx hJ
  let hC := centralOrdinaryQuarterTurns_maps_commonCartan hs hpos μ hμ hlen hform x
    (centralOrdinaryQuarterTurns_maps_ordinaryLevi hs hpos μ hμ hlen hform J x hx)
  let R := centralOrdinaryQuarterTurns_realSplit hs x
  let d := (centralSplitFunctionEquiv s hs).symm (Pi.single q 1)
  let H := centralOriginalRealSplitLinear s hs hpos μ hμ hlen hform
  have hR : R (R d) = d := R.left_inv d
  have h : F.onSplit.symm (H d) = H (R d) := by
    apply F.onSplit.injective
    rw [F.onSplit.apply_symm_apply]
    exact ((quarterTurn_split_real hs hpos μ hμ hlen hform x hC (R d)).trans
      (congrArg H hR)).symm
  change ν (F.onSplit.symm (H d)) = _
  rw [h, centralOrdinaryPositiveParameter_coordinate]
  have hd : R d = if x.val (centralSplitAxisRepresentative s q) < 0 then -d else d := by
    let E := centralSplitFunctionEquiv s hs
    have hdq : E d = Pi.single q 1 := E.apply_symm_apply _
    apply E.injective
    rw [apply_ite E, map_neg, hdq]
    funext i
    have hr : E (R d) i = if decide (x.val (centralSplitAxisRepresentative s i) < 0)
        then -(E d i) else E d i := rfl
    rw [hr, hdq]
    by_cases hi : i = q
    · subst i
      by_cases hq : x.val (centralSplitAxisRepresentative s q) < 0 <;> simp [hq]
    · split_ifs <;> simp [Pi.single_eq_of_ne hi]
  rw [hd]
  split_ifs
  · exact (congrArg ν (map_neg H d)).trans (map_neg ν (H d))
  · rfl

theorem centralOrdinaryQuarterTurns_parameter_real
    (hJ : (I).SameCompactRestrictions J)
    (ν : Module.Dual ℂ (G).splitSpace)
    (hν : ∀ (H : (G).splitSpace) (X : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] X → (ν H).im = 0) :
    let F := centralOrdinaryQuarterTurns_flagConjugacy hs hpos μ hμ hlen hform J x hx hJ
    ∀ (H : (G).splitSpace) (X : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] X → (F.parameter ν H).im = 0 := by
  let F := centralOrdinaryQuarterTurns_flagConjugacy hs hpos μ hμ hlen hform J x hx hJ
  let hC := centralOrdinaryQuarterTurns_maps_commonCartan hs hpos μ hμ hlen hform x
    (centralOrdinaryQuarterTurns_maps_ordinaryLevi hs hpos μ hμ hlen hform J x hx)
  change ∀ (H : (G).splitSpace) (X : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] X →
    (F.parameter ν H).im = 0
  intro H X hX
  obtain ⟨d, hd⟩ := centralOrdinarySplitProjection_exists_realSplit hs hpos μ hμ hlen hform J X
  have hH : H = centralOriginalRealSplitElement s hs hpos μ hμ hlen hform d := by
    have hp : J.splitProjection H.val.val = H :=
      Subtype.ext ((J.splitProjection_cartan H.val).trans
        (congrArg Subtype.val ((G).splitPart_id H)))
    exact hp.symm.trans ((congrArg J.splitProjection hX).trans (Subtype.ext (Subtype.ext hd)))
  let R := centralOrdinaryQuarterTurns_realSplit hs x
  have h : F.onSplit.symm H = centralOriginalRealSplitElement s hs hpos μ hμ hlen hform (R d) := by
    apply F.onSplit.injective
    rw [F.onSplit.apply_symm_apply, hH]
    exact ((quarterTurn_split_real hs hpos μ hμ hlen hform x hC (R d)).trans
      (congrArg (centralOriginalRealSplitElement s hs hpos μ hμ hlen hform) (R.left_inv d))).symm
  change (ν (F.onSplit.symm H)).im = 0
  rw [h]
  exact hν _ (centralRealSplitLinear s hs (R d)) rfl

private theorem quarterTurn_fixes_compact_cartan
    (hC : (G).cartan.map (e).toLieHom = (G).cartan) (H : (G).cartan)
    (hH : (G).thetaCartan H = H) :
    ((e).ofSubalgebras (G).cartan (G).cartan hC) H = H := by
  let v := (centralCommonCoordinates s hs H.val).val.toBlocks₁₁.diag
  let U := centralInvariantLift s hs v
  let K := centralAntiLift s hs v
  have hd : H.val = U + K := centralCommonCartan_decomposition s hs H
  have ht : complexificationLieEquiv (P).theta (H : g) = H.val := by
    rw [← (G).theta_include, hH]
  change complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) (H : g) = H.val at ht
  have htU : complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) U = -U :=
    centralComplexSplitSpan_theta_neg s hs ⟨U, centralInvariantLift_mem_splitSpan s hs v⟩
  have htK : complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) K = K :=
    centralAntiLift_theta_fixed s hs v
  rw [hd, map_add, htU, htK] at ht
  have hu : U = 0 := by
    have he : -U = U := add_right_cancel ht
    have h2 : (2 : ℂ) • U = 0 := by
      rw [two_smul]
      exact (congrArg (fun z ↦ z + U) he.symm).trans (neg_add_cancel U)
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hk : e K = K := by
    dsimp [K, centralAntiLift]
    rw [map_add, map_smul, centralOrdinaryQuarterTurns_fixes_content,
      centralOrdinaryQuarterTurns_fixes_content]
  apply Subtype.ext
  change e H.val = H.val
  rw [hd, hu, zero_add, hk]

/-- The untwisted fine character is invariant because its split
differential vanishes and the compact Cartan is fixed. -/
theorem centralOrdinaryQuarterTurns_fineWeight
    (hJ : (I).SameCompactRestrictions J)
    (hzero : ∀ H : (G).splitSpace, ((G).lambda - (G).rhoU) H.val = 0) :
    let F := centralOrdinaryQuarterTurns_flagConjugacy hs hpos μ hμ hlen hform J x hx hJ
    ∀ H : (G).cartan, ((G).lambda - (G).rhoU) (F.onCartan H) = ((G).lambda - (G).rhoU) H := by
  let F := centralOrdinaryQuarterTurns_flagConjugacy hs hpos μ hμ hlen hform J x hx hJ
  let hC := centralOrdinaryQuarterTurns_maps_commonCartan hs hpos μ hμ hlen hform x
    (centralOrdinaryQuarterTurns_maps_ordinaryLevi hs hpos μ hμ hlen hform J x hx)
  refine F.fineWeight_invariant hzero ?_ (fun _ ↦ rfl)
  intro H
  apply quarterTurn_fixes_compact_cartan hs hpos μ hμ hlen hform x hC
  rw [(G).splitPart_apply, map_sub, map_smul, map_sub, (G).theta_involutive]
  module

private theorem commute_change_frame {R : Type*} [Monoid R] {M N W W' : R}
    (hi : N * M = 1) (hw : Commute M W) (hw' : Commute M W') (Y : R) :
    W' * (M * Y * N) * W * M = M * (W' * Y * W) := by
  rw [mul_assoc _ W M, ← hw.eq, ← mul_assoc _ M W, mul_assoc W' _ M,
    mul_assoc (M * Y) N M, hi, mul_one, ← mul_assoc W' M Y, ← hw'.eq]
  simp only [mul_assoc]

private theorem quarterTurn_change_frame
    (F : Matrix.symplecticGroup (Fin n) ℝ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (N Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hw : Commute M F.val) (hi : N * M.map Complex.ofRealHom = 1) :
    F⁻¹.val.map (algebraMap ℝ ℂ) * (M.map Complex.ofRealHom * Y * N) *
        F.val.map (algebraMap ℝ ℂ) * M.map Complex.ofRealHom =
      M.map Complex.ofRealHom *
        (F⁻¹.val.map (algebraMap ℝ ℂ) * Y * F.val.map (algebraMap ℝ ℂ)) := by
  have hl : F⁻¹.val * F.val = 1 := congrArg Subtype.val (inv_mul_cancel F)
  have hr : F.val * F⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel F)
  have hw' : Commute M F⁻¹.val := by
    change M * F⁻¹.val = F⁻¹.val * M
    calc
      _ = F⁻¹.val * (F.val * M) * F⁻¹.val := by rw [← mul_assoc, hl, one_mul]
      _ = F⁻¹.val * M := by rw [← hw.eq, ← mul_assoc, mul_assoc _ F.val, hr, mul_one]
  have hc (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (h : Commute M W) :
      Commute (M.map Complex.ofRealHom) (W.map (algebraMap ℝ ℂ)) := by
    have he : (Complex.ofRealHom : ℝ → ℂ) = algebraMap ℝ ℂ := by funext t; rfl
    change M.map Complex.ofRealHom * W.map (algebraMap ℝ ℂ) =
      W.map (algebraMap ℝ ℂ) * M.map Complex.ofRealHom
    simpa only [Matrix.map_mul, he] using congrArg
      (fun Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ Z.map Complex.ofRealHom) h.eq
  exact commute_change_frame hi (hc _ hw) (hc _ hw') Y

private theorem quarterTurn_mixed_matrix (X : g) :
    (A (e X)).val * (splitFlagSignChangeMatrix (fun i ↦ decide (x.val i < 0))).map Complex.ofRealHom =
    (splitFlagSignChangeMatrix (fun i ↦ decide (x.val i < 0))).map Complex.ofRealHom * (A X).val := by
  let D := compactSymplecticDefiningPoints n
  let M := splitFlagSignChangeMatrix (fun i ↦ decide (x.val i < 0))
  have hm : (D k).val.val = M.map Complex.ofRealHom :=
    (compactSymplecticDefiningPoints_matrix n k).trans (centralOrdinaryQuarterTurns_point_matrix hs x)
  have hi : (D k⁻¹).val.val * (D k).val.val = 1 :=
    congrArg (fun z ↦ z.val.val)
      ((map_mul D k⁻¹ k).symm.trans ((congrArg D (inv_mul_cancel k)).trans (map_one D)))
  have ha : (symplecticComplexification (e X)).val =
      (D k).val.val * (symplecticComplexification X).val * (D k⁻¹).val.val := by
    rw [centralOrdinaryQuarterTurns_lieEquiv, atPointLieEquiv_apply]
    exact compactOriginalAdjoint_atPoint n k X
  rw [hm] at hi ha
  rw [centralRealSplitCoordinates_matrix, centralRealSplitCoordinates_matrix, ha]
  exact quarterTurn_change_frame (centralRealCartanChange s hs) M (D k⁻¹).val.val
    (symplecticComplexification X).val (centralOrdinaryQuarterTurns_commute_frame hs x) hi

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "L" => centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform
local notation "C" => centralLinearLeviCoordinates s hs hpos μ hμ hlen hform

private theorem quarterTurn_block_entry (u : Fin n → ℝ)
    (D D' : Matrix (Fin n) (Fin n) ℂ)
    (hm : Matrix.fromBlocks D' 0 0 (-D'.transpose) *
        (splitFlagSignChangeMatrix (fun i ↦ decide (u i < 0))).map Complex.ofRealHom =
      (splitFlagSignChangeMatrix (fun i ↦ decide (u i < 0))).map Complex.ofRealHom *
        Matrix.fromBlocks D 0 0 (-D.transpose))
    (i j : Fin n) (hij : u i = u j) :
    D' i j = if u i < 0 then -D j i else D i j := by
  let ε (a : Fin n) := decide (u a < 0)
  let c := Matrix.diagonal (fun i ↦ if ε i then (0 : ℂ) else 1)
  let d := Matrix.diagonal (fun i ↦ if ε i then (1 : ℂ) else 0)
  have hc : (splitFlagSignChangeMatrix (fun i ↦ decide (u i < 0))).map Complex.ofRealHom =
      Matrix.fromBlocks c (-d) d c := by
    simp [c, d, ε, splitFlagSignChangeMatrix, Matrix.fromBlocks_map, Matrix.diagonal_map, apply_ite]
  rw [hc, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hm
  split_ifs with hneg
  · have h := congrArg (fun Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
      Y (.inl i) (.inr j)) hm
    have hj : u j < 0 := hij ▸ hneg
    simpa [d, ε, hneg, hj, Matrix.mul_diagonal, Matrix.diagonal_mul] using congrArg Neg.neg h
  · have h := congrArg (fun Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
      Y (.inl i) (.inl j)) hm
    have hj : ¬ u j < 0 := hij ▸ hneg
    simpa [c, ε, hneg, hj, Matrix.mul_diagonal, Matrix.diagonal_mul] using h

private theorem quarterTurn_fiber_action
    (Z Z' : elementCentralizer (centralRegularComplexSplit s hs))
    (hZ : e Z.val = Z'.val) (q : Fin (n - s)) :
    let f := (centralRealOrdinaryLeviFiberLieEquiv s hs).symm
    f Z' q = if x.val (centralSplitAxisRepresentative s q) < 0
      then -(f Z q).transpose else f Z q := by
  intro f
  let D (V : elementCentralizer (centralRegularComplexSplit s hs)) :=
    centralOrdinaryCompactFiberAssembly s hs (f V)
  have hD (V : elementCentralizer (centralRegularComplexSplit s hs)) :
      (A V.val).val = Matrix.fromBlocks (D V) 0 0 (-(D V).transpose) := by
    have h := congrArg Subtype.val (centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs
      ((centralRealOrdinaryLeviFiberLieEquiv s hs).symm V))
    rw [LieEquiv.apply_symm_apply] at h
    exact h
  have hm := quarterTurn_mixed_matrix hs x Z.val
  rw [hZ, hD, hD] at hm
  have hf (V : elementCentralizer (centralRegularComplexSplit s hs)) (i j : Fib q) :
      D V i.val j.val = f V q i j :=
    congrArg (fun m : Matrix (Fib q) (Fib q) ℂ ↦ m i j)
      (centralOrdinaryCompactFiberAssembly_submatrix s hs (f V) q)
  apply Matrix.ext
  intro i j
  have hij := centralSplitFunction_eq_of_axis_eq s hs x i.val j.val (i.property.trans j.property.symm)
  have hi : x.val i.val = x.val (centralSplitAxisRepresentative s q) :=
    centralSplitFunction_eq_of_axis_eq s hs x _ _
      (i.property.trans ((centralSplitAxis_eq_iff s hs q _).mpr (Or.inl rfl)).symm)
  have he := quarterTurn_block_entry x.val (D Z) (D Z') hm i.val j.val hij
  rw [hf, hf, hf, hi] at he
  split_ifs at he ⊢ <;> exact he

/-- On each ordinary factor the same change of frame acts by the
identity or by negative transpose on its Lie algebra. -/
private theorem quarterTurn_ordinary_factor (hL : (G).levi.map (e).toLieHom = (G).levi)
    (Z : (G).levi) (q : Fin (n - s)) :
    (C).lieEquiv (((e).ofSubalgebras (G).levi (G).levi hL) Z) q =
      if x.val (centralSplitAxisRepresentative s q) < 0
      then -((C).lieEquiv Z q).transpose else (C).lieEquiv Z q :=
  quarterTurn_fiber_action hs x Z (((e).ofSubalgebras (G).levi (G).levi hL) Z) rfl q

theorem centralOrdinaryQuarterTurns_plane (hL : (G).levi.map (e).toLieHom = (G).levi)
    (q : OrdinaryInduction.LinearLeviPlaneIndices (Fib)) (Z : (G).levi) :
    let π := OrdinaryInduction.LinearLeviCoordinates.plane (Fib) L C q
    π (((e).ofSubalgebras (G).levi (G).levi hL) Z) =
      if x.val (centralSplitAxisRepresentative s q.val) < 0
      then planeInverseTransposeLieEquiv (π Z) else π Z := by
  let a := (C).planeIndex q
  let Y := Matrix.reindexLieEquiv a.symm ((C).lieEquiv Z q.val)
  change planeTracelessProjection
    (Matrix.reindexLieEquiv a.symm ((C).lieEquiv (((e).ofSubalgebras (G).levi (G).levi hL) Z) q.val)) =
      if x.val (centralSplitAxisRepresentative s q.val) < 0 then
        planeInverseTransposeLieEquiv (planeTracelessProjection Y) else planeTracelessProjection Y
  rw [quarterTurn_ordinary_factor hs hpos μ hμ hlen hform x hL]
  split_ifs
  · exact planeTracelessProjection_inverseTranspose Y
  · rfl

private theorem quarterTurn_coefficient_equiv
    (hL : (G).levi.map (e).toLieHom = (G).levi)
    (Z : Representations.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) L C) (C).compact
      (centralOrdinarySubsetSign s hs S)) :
    let θ := (e).ofSubalgebras (G).levi (G).levi hL
    ∃ U : Z.V ≃ₗ[ℂ] Z.V,
      (∀ a z, U (Z.action a z) = Z.action (θ a) (U z)) ∧
      (U.toLinearMap.rTensor O).comp Z.coact = Z.coact.comp U.toLinearMap := by
  intro θ
  let E := Finset.univ.filter (fun q : OrdinaryInduction.LinearLeviPlaneIndices (Fib) ↦
    x.val (centralSplitAxisRepresentative s q.val) < 0)
  refine R.exists_cartanEquiv_on E θ.toLieHom ?_
  intro q X
  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
  exact centralOrdinaryQuarterTurns_plane hs hpos μ hμ hlen hform x hL q X

private theorem quarterTurn_fine_adjoint_inverse (hQ : (Q).l.map (e).toLieHom = (Q).l)
    (q : WithConv (B →ₐ[ℂ] ℂ)) (hq : q.ofConv.comp (Q).restriction.toAlgHom = (k).ofConv)
    (z : (Q).l) :
    atPoint q⁻¹.ofConv (Q).leviPair.adjoint z =
      ((e).ofSubalgebras (Q).l (Q).l hQ).symm z := by
  let θ := (e).ofSubalgebras (Q).l (Q).l hQ
  have h := quarterTurn_fine_adjoint hs hpos μ hμ hlen hform x hQ q hq
    (atPoint q⁻¹.ofConv (Q).leviPair.adjoint z)
  rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at h
  exact θ.injective (h.symm.trans (θ.apply_symm_apply z).symm)

set_option maxHeartbeats 1200000 in
/-- The two original quotient maps are carried to the normalized
ordinary and fine principal series at one and the same parameter. -/
theorem centralOrdinaryQuarterTurns_prescribed
    (hJ : (I).SameCompactRestrictions J)
    (Z : Representations.{0} J.leviPair)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) L C) (C).compact
      (centralOrdinarySubsetSign s hs S))
    (γ : Representations.{0} J.cartanPair) (ν : Module.Dual ℂ (G).splitSpace)
    (hγ : OrdinaryInduction.IsFineAt γ ((G).lambda - (G).rhoU))
    (hzero : ∀ H : (G).splitSpace, ((G).lambda - (G).rhoU) H.val = 0) :
    let F := centralOrdinaryQuarterTurns_flagConjugacy hs hpos μ hμ hlen hform J x hx hJ
    QuarterTurnQuotients F Z γ ν := by
  intro F
  let hL := centralOrdinaryQuarterTurns_maps_ordinaryLevi hs hpos μ hμ hlen hform J x hx
  let hQ := centralOrdinaryQuarterTurns_maps_fineLevi hs hpos μ hμ hlen hform x
  obtain ⟨U, hUL, hUZ⟩ := quarterTurn_coefficient_equiv hs hpos μ hμ hlen hform J x hL Z S R
  obtain ⟨k₁, hk₁, _⟩ := centralOrdinaryQuarterTurns_inner_point hs x hpos μ hμ hlen hform J hJ
  have hc₀ := centralOrdinaryQuarterTurns_commutes_ordinary_coordinate hs x hpos μ hμ hlen hform J hJ
  have hc₁ := centralOrdinaryQuarterTurns_commutes_inner_coordinate hs x hpos μ hμ hlen hform J hJ k₁ hk₁
  have h₀ := quarterTurn_quotients_of_conjugacy (J := J) F Z γ ν k k₁ hc₀ hc₁
    (fun z ↦ (centralOrdinaryQuarterTurns_symm_apply hs x z.val).symm.trans (F.outerChange_val z))
    (fun z ↦ (quarterTurn_fine_adjoint_inverse hs hpos μ hμ hlen hform x hQ k₁ hk₁ z.val).trans
      (F.innerChange_val z))
    U hUZ.symm hUL hγ
    (centralOrdinaryQuarterTurns_fineWeight hs hpos μ hμ hlen hform J x hx hJ hzero)
  exact h₀

end Transport

end ClassicalFPP.SectionFour
