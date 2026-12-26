import ClassicalFPP.SectionFourLemma47SourceCharacter
import ClassicalFPP.SectionFourLemma47SourceDetection
import ClassicalFPP.SectionFourLemma47InducingEigenline
import ClassicalFPP.SectionFourLemma47SplitPointSeparation

/-! Multiplicity one in the original normalized standard module. -/

noncomputable section

open Matrix WithConv LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n m R j b : ℕ}
local notation "I" => Fin (n + 1)
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "Rot" => Lemma47CompactRotationProduct R j b m
local notation "F" => Lemma47CompactReflectionProduct R
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "C" => ℂ ⊗[ℝ] A₀
local notation "V" δ => (Fin (δ).dim → ℂ)
local notation "ρ" δ => originalCompactMatrixAction (n + 1) (δ).action
local notation "χ" => (lemma47LowestCompactCharacter (m := m) (j := j) (b := b))
local notation "φ" => lemma47CompactReflectionAction R j b m
local notation "Row" => EnlargedCompactWeight.Coordinates R j b m

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp
private local instance (l : ℕ) : FiniteDimensional ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) :=
  Module.Finite.of_injective (LieAlgebra.Symplectic.sp (Fin l) ℝ).incl.toLinearMap Subtype.val_injective
private local instance (δ : CompactType A₀) : LieRingModule (Matrix I I ℂ) (V δ) :=
  LieRingModule.compLieHom (V δ) (ρ δ)
private local instance (δ : CompactType A₀) : LieModule ℂ (Matrix I I ℂ) (V δ) :=
  LieModule.compLieHom (V δ) (ρ δ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "r" => lemma47SplitCompactComplexRestriction w
local notation "g" => (lemma47CompactIsotropicFrame (n := n + 1) (m := m) (R := R) (j := j) (b := b) e)
local notation "a" => lemma47NativePointOfMatrix (n + 1) (g)
local notation "eRow" => ((lemma47ProductAxes (R := R) (j := j) (b := b) (m := m)).trans e)
local notation "p" => (lemma47SplitRotationPoint (n := n + 1) (m := m) (R := R) (j := j) (b := b) e d hd he)
local notation "eC" => (lemma47SplitCompactReflectionEquiv (n := n + 1) (m := m) (R := R) (j := j) (b := b) e d hd he)
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n + 1) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "std" => (lemma47SplitStandardModule (n := n + 1) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

include e d hd he in
private theorem original_multiplicity_point_picture
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    {U : Type} [AddCommGroup U] [Module ℂ U] (Z : TauCeti.Comodule ℂ B U)
    (δ : CompactType A₀) (μ : I → ℤ) (e₀ : Row ≃ I)
    (hμ : ∀ i, μ i = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm i))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    {K : Type} [Group K] (eK : K ≃* WithConv (B →ₐ[ℂ] ℂ))
    (ρc : Representation ℂ K (V δ)) (σ : Representation ℂ K U)
    (hρc : ∀ (q : WithConv (B →ₐ[ℂ] ℂ)) (x : V δ),
      ρc (eK.symm q) x = atPoint (q.ofConv.comp (r).toAlgHom) δ.action x)
    (hσ : ∀ (q : WithConv (B →ₐ[ℂ] ℂ)) (z : U), σ (eK.symm q) z = atPoint q.ofConv Z z)
    (hfinite : Module.finrank ℂ (lemma47InducingCharacterSubspace e d hd he Z A k) = 1)
    (hcompatible : ∀ f : (V δ) →ₗ[ℂ] U,
      (∀ (q : B →ₐ[ℂ] ℂ) (x : V δ), f (atPoint (q.comp (r).toAlgHom) δ.action x) = atPoint q Z (f x)) →
      ∀ (β : I → ℤ) (x : V δ),
        (∀ i, (ρ δ) (Matrix.single i i (1 : ℂ)) x = (β i : ℂ) • x) →
        f (atPoint (a).ofConv δ.action x) ≠ 0 →
        (∀ i, (lemma47ProductWeight e β).lower i ≤ (lemma47ProductWeight e β).upper i) →
        (lemma47ProductWeight e β).Compatible (A : ℤ) k) :
    Module.finrank ℂ (ρc.IntertwiningMap σ) = 1 := by
  let η : Rot ⋊[φ] F ≃* K := (eC).trans eK.symm
  let aK : Rot →* K := η.toMonoidHom.comp SemidirectProduct.inl
  have haK (x : Rot) : aK x = eK.symm (p x) := rfl
  have hcap (i : I) : μ i ≤ (A : ℤ) := by
    rw [hμ]
    rcases e₀.symm i with (j | j) | ((j | j) | j) <;>
      simp [EnlargedCompactWeight.row, EnlargedCompactWeight.original]
  let β := lemma47SourceWeight e (A : ℤ) k
  let U₀ := weightSpace (V δ) ((matrixRowWeight (n + 1) (fun i ↦ (β i : ℂ))) : matrixDiagonalLie (n + 1) → ℂ)
  have hU : Module.finrank ℂ U₀ = 1 :=
    (lemma47_original_source_product_weight δ (A : ℤ) k e₀ (eRow) μ hμ hδ).2
  have hU0 : U₀.toSubmodule ≠ ⊥ := by
    change Module.finrank ℂ U₀.toSubmodule = 1 at hU
    intro heq
    rw [heq] at hU
    simp at hU
  obtain ⟨v, hvU, hv⟩ := U₀.ne_bot_iff.mp hU0
  have hvD := (mem_weightSpace _ v).mp hvU
  obtain ⟨l, hl, hvχ, hlχ⟩ := lemma47SourceCharacter e d hd he A hA.ne' k δ μ hcap hδ v hv hvD
  let v₀ := atPoint (a).ofConv δ.action v
  let l₀ := l.comp (atPoint ((a)⁻¹).ofConv δ.action)
  have hcancel (x : V δ) : atPoint ((a)⁻¹).ofConv δ.action (atPoint (a).ofConv δ.action x) = x := by
    have h : (a)⁻¹ * (a) = 1 := inv_mul_cancel (a)
    rw [← atPoint_convMul, h, atPoint_convOne]
  have hl₀ : l₀ v₀ = 1 := by
    change l (atPoint ((a)⁻¹).ofConv δ.action (atPoint (a).ofConv δ.action v)) = 1
    rwa [hcancel]
  have hv₀χ (x : Rot) : ρc (η (SemidirectProduct.inl x)) v₀ = (χ A k x : ℂ) • v₀ := by
    as_aux_lemma =>
      change ρc (aK x) v₀ = _
      rw [haK]
      rw [hρc (p x) v₀]
      change atPoint ((p x).ofConv.comp (r).toAlgHom) δ.action (atPoint (a).ofConv δ.action v) = _
      rw [lemma47FramedCompact_eval e d, hvχ x, map_smul]
  have hl₀χ (x : Rot) (y : V δ) :
      l₀ (ρc (η (SemidirectProduct.inl x)) y) = (χ A k x : ℂ) • l₀ y := by
    as_aux_lemma =>
      have hy : atPoint (a).ofConv δ.action (atPoint ((a)⁻¹).ofConv δ.action y) = y := by
        have h : (a) * (a)⁻¹ = 1 := mul_inv_cancel (a)
        rw [← atPoint_convMul, h, atPoint_convOne]
      have ht := lemma47FramedCompact_eval e d δ (p x) (atPoint ((a)⁻¹).ofConv δ.action y)
      rw [hy] at ht
      change l₀ (ρc (aK x) y) = _
      rw [haK]
      change l (atPoint ((a)⁻¹).ofConv δ.action (ρc (eK.symm (p x)) y)) = _
      rw [hρc (p x) y, ht, hcancel, hlχ] <;> rfl
  let L := lemma47InducingCharacterSubspace e d hd he Z A k
  have hL : Module.finrank ℂ L = 1 := hfinite
  have hL0 : L ≠ ⊥ := by
    intro heq
    rw [heq] at hL
    simp at hL
  obtain ⟨z, hzL, hz⟩ := L.ne_bot_iff.mp hL0
  have hzχ (x : Rot) : σ (η (SemidirectProduct.inl x)) z = (χ A k x : ℂ) • z := by
    change σ (aK x) z = _
    rw [haK]
    exact (hσ (p x) z).trans ((mem_lemma47InducingCharacterSubspace e d hd he Z A k z).mp hzL x)
  have hLσ : compactCharacterSpace (D := Rot) (H := K) σ aK (χ A k) = L := by
    ext z
    rw [mem_compactCharacterSpace, mem_lemma47InducingCharacterSubspace]
    simp only [haK, hσ]
  have hfinσ : Module.finrank ℂ (compactCharacterSpace (D := Rot) (H := K) σ aK (χ A k)) = 1 := by
    rwa [hLσ]
  have hdetect (f : ρc.IntertwiningMap σ) (hf : f ≠ 0) : f v₀ ≠ 0 := by
    let fLin : (V δ) →ₗ[ℂ] U := f.toLinearMap
    have hpoint (q : B →ₐ[ℂ] ℂ) (x : V δ) :
        fLin (atPoint (q.comp (r).toAlgHom) δ.action x) = atPoint q Z (fLin x) := by
      let qK : K := eK.symm (toConv q)
      calc
        _ = fLin (ρc qK x) := congrArg fLin (hρc (toConv q) x).symm
        _ = σ qK (fLin x) := f.isIntertwining _ _ qK x
        _ = _ := hσ (toConv q) (fLin x)
    have hne : fLin ≠ 0 := fun h ↦ hf (Representation.IntertwiningMap.ext h)
    change fLin (atPoint (a).ofConv δ.action v) ≠ 0
    exact lemma47_original_hom_detects_extremal (n := n) (m := m) (R := R) (j := j)
      (b := b) e d hd he (A : ℤ) k (U := U) Z δ μ e₀ hμ hδ fLin hne hpoint
      (hcompatible fLin hpoint) v hv hvD
  have hχ := @lemma47Lowest_reflectedCharacter_injective R j b m A k hk
  let rotGroup : Group Rot := inferInstance
  let refGroup : Group F := inferInstance
  let refFinite : Fintype F := inferInstanceAs (Fintype (Fin R → RealPlane.planeComplexReflections))
  let sourceAdd : AddCommGroup (V δ) := inferInstance
  let sourceModule : Module ℂ (V δ) := inferInstance
  let multiplicity := @compactIntertwining_finrank_one_of_reflection_functional Rot F (V δ) U
    rotGroup refGroup refFinite sourceAdd sourceModule ‹AddCommGroup U› ‹Module ℂ U›
  let multiplicity := multiplicity (φ) (K := K)
  let multiplicity := multiplicity η
  let multiplicity := multiplicity ρc σ
  let multiplicity := multiplicity (χ A k)
  let multiplicity := multiplicity hχ
  let multiplicity := multiplicity v₀ z hz l₀ hl₀
  let multiplicity := multiplicity hv₀χ
  let multiplicity := multiplicity hzχ hl₀χ
  let multiplicity := multiplicity hfinσ
  exact multiplicity hdetect

include e d hd he in
/-- The enlarged lowest type has multiplicity one in the normalized
ordinary standard module with the prescribed inducing coefficient. -/
theorem lemma47_original_multiplicity
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    {E : Type} [AddCommGroup E] [Module ℂ E] (Y : HarishChandraAction (originalSymplecticCartanPair m) E)
    (hY : Y.IsIrreducible) (u : E) (hu : u ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ, originalCompactMatrixAction m Y.compactAction X u =
      ((A : ℂ) * X.trace) • u)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u = 0)
    (δ : CompactType A₀) (μ : I → ℤ) (e₀ : Row ≃ I)
    (hμ : ∀ i, μ i = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm i))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (t : Lemma47SplitBlock R j b → ℂ) :
    let S := std A k hk Y.toGKModule t
    letI := S.coaction
    letI := δ.action
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ C (V δ) S.V) = 1 := by
  intro S
  let c := corestrictRationalComodule (r).toCoalgHom δ.action
  let Z := indcoef A k hk Y.toGKModule
  let ρc : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) (V δ) := pointRepresentation c
  let σ : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) Z.V := pointRepresentation Z.coaction
  let E₁ := pointHomEquiv
    (lemma47SplitCompactAlgebraicPointsSeparate (R := R) (j := j) (b := b) (m := m) e d hd he)
    c Z.coaction
  refine (lemma47SplitStandardModule_finrank e d hd he A k hk Y.toGKModule t δ.action).trans
    (E₁.finrank_eq.trans ?_)
  change Module.finrank ℂ (ρc.IntertwiningMap σ) = 1
  refine original_multiplicity_point_picture (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he
    A hA k hk (U := Z.V) Z.coaction δ μ e₀ hμ hδ (K := WithConv (B →ₐ[ℂ] ℂ))
    (MulEquiv.refl _) ρc σ
    (fun q x ↦ pairCoordinate_corestrict_atPoint (r) δ.action q.ofConv x) (fun _ _ ↦ rfl)
    (lemma47InducingCharacterSpace e d hd he A k hk Y hY u hu hscalar hlower) ?_
  intro f hf β x hx hv horder
  exact lemma47_detected_weight_compatible e d hd he A hA k hk Y hY u hu hscalar hlower
    δ.action β x hx f hf hv horder

end ClassicalFPP.SectionFour
