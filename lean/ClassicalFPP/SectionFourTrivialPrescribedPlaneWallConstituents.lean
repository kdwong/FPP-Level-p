import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialPrescribedWallTraces
import ClassicalFPP.SectionFourTrivialActualWallRows
import ClassicalFPP.SectionFourTrivialWallRotationEigenvalue
import ClassicalFPP.SectionFourLemma47ProductConstituents

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false

open Matrix LieAlgebra LieModule Representation Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2600
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

private local instance (d : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin d) ℝ) := isKilling_sp
private local instance (d : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin d) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}
local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "C" => compactSymplecticCoordinateAlgebra r
local notation "W" μ => originalNativeCompactWeight r (fun i ↦ ((μ i : ℤ) : ℂ))
local notation "Vec" τ => (Fin (τ).dim → ℂ)
local notation "Qt" ξ => (matrixRowWeight r (fun i ↦ ((ξ i : ℤ) : ℂ)) : matrixDiagonalLie r → ℂ)

private local instance (τ : CompactType C) : LieRingModule (Matrix (Fin r) (Fin r) ℂ) (Vec τ) :=
  LieRingModule.compLieHom (Vec τ) (originalCompactMatrixAction r τ.action)
private local instance (τ : CompactType C) : LieModule ℂ (Matrix (Fin r) (Fin r) ℂ) (Vec τ) :=
  LieModule.compLieHom (Vec τ) (originalCompactMatrixAction r τ.action)

private def planeConstituentMatrixAction (τ : CompactType C) (M : Matrix (Fin r) (Fin r) ℂ)
    (u : Vec τ) : Vec τ :=
  let α : Matrix (Fin r) (Fin r) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Vec τ) :=
    originalCompactMatrixAction r (V := Vec τ) τ.action
  α M u

private def planeConstituentPointAction (τ : CompactType C) (p : (ℂ ⊗[ℝ] C) →ₐ[ℂ] ℂ) :
    Module.End ℂ (Vec τ) :=
  atPoint (V := Vec τ) p τ.action

private def planeWallEvaluationEquivariant (τ : CompactType C)
    {E V : Type} [CommRing E] [Bialgebra ℂ E] [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ E V) (res : (ℂ ⊗[ℝ] C) →ₐ[ℂ] E)
    (F : (Vec τ) →ₗ[ℂ] V) : Prop :=
  ∀ (p : E →ₐ[ℂ] ℂ) (u : Vec τ),
    F (planeConstituentPointAction (n := n) τ (p.comp res) u) =
      atPoint («B» := E) (V := V) p c (F u)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d)
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ j, 0 < k j)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (u₀ : H.obj.V) (hu₀ : u₀ ≠ 0)
    (hscalar : ∀ M : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction M u₀ = ((A : ℂ) * M.trace) • u₀)
    (hlower : ∀ M : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower M)) u₀ = 0)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1))) (μ ν : Fin (n + 1) → ℤ)
    (e₀ : EnlargedCompactWeight.Coordinates R j b m ≃ Fin (n + 1))
    (hμ : ∀ j, μ j = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm j))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ j, ν j ≤ (A : ℤ) + 1)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (hτ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight τ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))))
    (hocc : τ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare (n + 1))))

local notation "x" => @lemma47SplitAxis (n + 1) (Fin m) (Lemma47SplitBlock R j b) I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "res" => lemma47SplitCompactComplexRestriction x
local notation "q₀" => lemma47NativePointOfMatrix r (lemma47CompactIsotropicFrame e)
local notation "f" => lemma47ProductBlockLabel (n := n) e
local notation "ord" => lemma47WallOrder e

private def planeInducingCoefficient (H₀ : Representations (originalSymplecticCartanPair m).pairCoordinates) :
    Representations (lemma47SplitLeviPair x) :=
  lemma47SplitInducingCoefficient e d hd he A k hk H₀

include hA hH u₀ hu₀ hscalar hlower δ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc in
/-- A contributing compact constituent at the prescribed plane-and-line
wall has active degree (k) or (k+1). The highest vector and the
ordered active axes lie in the actual matrix block. -/
theorem prescribedPlaneLineWall_contributing_degree (p : Fin R) (q : Fin b) :
    let p₀ : J := .inl p
    let q₀' : J := .inr (.inr q)
    let h : p₀ ≠ q₀' := Sum.inl_ne_inr
    let L : Option J → Option {j : J // j ≠ q₀'} := ComplementaryRootSignature.exchangeBlockMap p₀ q₀' h
    let active := some (⟨p₀,h⟩ : {j : J // j ≠ q₀'})
    ∀ (D : Subrepresentation (matrixBlockPointRepresentation (L ∘ f) τ.action)), IsAtom D →
    let Z := planeInducingCoefficient e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ (F : (Vec τ) →ₗ[ℂ] Z.V),
      (∃ u : Vec τ, u ∈ D.toSubmodule ∧
        F (planeConstituentPointAction (n := n) τ (q₀).ofConv u) ≠ (0 : Z.V)) →
      planeWallEvaluationEquivariant (n := n) τ (E := B) (V := Z.V) Z.coaction (res).toAlgHom F →
      ∃ (g : Fin 3 ≃ {i : Fin r // (L ∘ f) i = active}) (ξ : Fin r → ℤ) (u : D.toSubmodule),
        (u : Vec τ) ≠ 0 ∧ (u : Vec τ) ∈ weightSpace (Vec τ) (Qt ξ) ∧
        (∀ i j : Fin r, (L ∘ f) i = (L ∘ f) j → ord i < ord j →
          planeConstituentMatrixAction (n := n) τ (Matrix.single i j (1 : ℂ)) (u : Vec τ) = 0) ∧
        StrictMono (fun j ↦ ord (g j).val) ∧
        (ξ (g 0).val - ξ (g 2).val = k p ∨ ξ (g 0).val - ξ (g 2).val = k p + 1) := by
  intro p₀ q₀' h L active D hD Z F hF hCov
  have hsize : Fintype.card {i : Fin r // (L ∘ f) i = active} = 3 := by
    change Fintype.card {i : Fin r // (lemma47ProductBlockLabel e i).bind
      (splitExchangeWallLabels p₀ q₀' h) = some ⟨p₀,h⟩} = 3
    rw [lemma47_wall_exchange_card e p₀ q₀' h]
    simp [p₀,q₀']
  obtain ⟨g,ξ,u,ε,hu,hξ,hupper,hε,hord,hrow,η,z,hz,hη,hraise⟩ :=
    lemma47_wall_row_of_contributing_atom e d hd he L active
      (ComplementaryRootSignature.exchangeBlockMap_off_active p₀ q₀' h) 3 hsize A hA k hk
      (3 * (A : ℤ) - k p - 1) (prescribedPlaneLineWall_original_trace e p q A k)
      H hH u₀ hu₀ hscalar hlower δ τ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc D hD F hF hCov
  exact ⟨g, ξ, u, hu, hξ, hupper, hord,
    lemma47_planeLine_wall_spread e p q A ε k τ D hD g ξ u hu hξ hupper hord hrow η z hz hη hraise⟩

private def planeRotationEigenvector (τ : CompactType C) (i j : Fin (n + 1))
    (v : Vec τ) (c : ℂ) : Prop :=
  Complex.I • planeConstituentMatrixAction (n := n) τ
    (Matrix.single j i (1 : ℂ) - Matrix.single i j 1) v = c • v

set_option pp.proofs true in
set_option pp.explicit true in
set_option pp.maxSteps 20000 in
include hA hH u₀ hu₀ hscalar hlower δ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc in
/-- The active plane circle in a contributing constituent has only
integral weights in the interval from `-(k+1)` to `k+1`. The
two circle axes may be any two distinct axes of the active block. -/
theorem prescribedPlaneLineWall_rotation_bound
    (p : Fin R) (q : Fin b) :
    let p₀ : J := .inl p
    let q₀' : J := .inr (.inr q)
    let h : p₀ ≠ q₀' := Sum.inl_ne_inr
    let L : Option J → Option {j : J // j ≠ q₀'} := ComplementaryRootSignature.exchangeBlockMap p₀ q₀' h
    let active := some (⟨p₀,h⟩ : {j : J // j ≠ q₀'})
    ∀ (D : Subrepresentation (matrixBlockPointRepresentation (L ∘ f) τ.action)), IsAtom D →
    let Z := planeInducingCoefficient e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ (F : (Vec τ) →ₗ[ℂ] Z.V),
      (∃ u : Vec τ, u ∈ D.toSubmodule ∧
        F (planeConstituentPointAction (n := n) τ (q₀).ofConv u) ≠ (0 : Z.V)) →
      planeWallEvaluationEquivariant (n := n) τ (E := B) (V := Z.V) Z.coaction (res).toAlgHom F →
      ∀ i j : Fin r, (L ∘ f) i = active → (L ∘ f) j = active → i ≠ j →
        ∀ (v : D.toSubmodule) (c : ℂ), (v : Vec τ) ≠ 0 →
          planeRotationEigenvector (n := n) τ i j (v : Vec τ) c →
          ∃ z : ℤ, c = (z : ℂ) ∧ |z| ≤ (k p : ℤ) + 1 := by
  intro p₀ q₀' h L active D hD Z F hF hCov i j hi hj hij v c hv heig
  obtain ⟨g,ξ,u,hu,hξ,hupp,hord,hspread⟩ :=
    prescribedPlaneLineWall_contributing_degree e d hd he A hA k hk H hH u₀ hu₀ hscalar
      hlower δ τ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc p q D hD F hF hCov
  obtain ⟨β,hc,z,hzD,hz,hβ⟩ := matrixBlock_rotation_eigenvalue_mem τ (L ∘ f) D i j
    (hi.trans hj.symm) hij (original_integral_weights_span τ ν hτ) v hv c heig
  have hfirst (a : Fin r) (ha : (L ∘ f) a = (L ∘ f) (g 0).val) :
      ord (g 0).val ≤ ord a := by
    obtain ⟨l,hl⟩ := g.surjective ⟨a,ha.trans (g 0).property⟩
    rw [← show (g l).val = a from congrArg Subtype.val hl]
    exact hord.monotone (Fin.zero_le l)
  have hlast (a : Fin r) (ha : (L ∘ f) a = (L ∘ f) (g 2).val) :
      ord a ≤ ord (g 2).val := by
    obtain ⟨l,hl⟩ := g.surjective ⟨a,ha.trans (g 2).property⟩
    rw [← show (g l).val = a from congrArg Subtype.val hl]
    exact hord.monotone (Fin.le_last l)
  have h02 : (g 0).val ≠ (g 2).val := fun e ↦ (by decide : (0 : Fin 3) ≠ 2)
    (g.injective (Subtype.ext e))
  have hb := matrixBlockPointSubrepresentation_abs_sub_le_spread τ (L ∘ f) ord
    (fun _ _ _ h ↦ lemma47WallOrder_injective e h) D hD ξ u u.property hu hξ hupp
    β z hzD hz hβ (g 0).val (g 2).val j i ((g 0).property.trans (g 2).property.symm)
    (hj.trans (g 0).property.symm) (hi.trans (g 0).property.symm)
    h02 hij.symm hfirst hlast
  have hspreadBound : ξ (g 0).val - ξ (g 2).val ≤ (k p : ℤ) + 1 := by
    rcases hspread with h | h
    · rw [h]
      exact le_add_of_nonneg_right zero_le_one
    · exact h.le
  exact ⟨β j - β i, hc, hb.trans hspreadBound⟩

end ClassicalFPP.SectionFour
