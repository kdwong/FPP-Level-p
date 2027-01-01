import SharedGK.Modules.Basic
import AlgebraicFPP.VoganFullLevi

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

namespace SectionNine
open Descent RationalComodule SectionTen WithConv CompactMultiplicity
open SectionFour SectionFive ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Γ : PairConjugation P}
open Representation.IntertwiningMap (toLinearMapl)


/-- This assertion identifies the small compact type directly in the
spherical matrix representation. It makes no assertion about a sign. -/
def SmallCoordinates (Γ : PairConjugation P) (J : HC.{0} R.pair)
    (τ : CompactType A) (F : Factor) : Prop :=
  match F.kind with
  | .real => ResidualSphericalData R Γ J τ F 1 Matrix.transpose
  | .quaternionic => ResidualSphericalData R Γ J τ F 2 Matrix.adjugate
  | .complex _ => AdjointCoordinates R Γ J τ (fun i ↦ F.ν i / 2)

variable (Y : FullLevi) (X : HC.{0} R.pair) (δ : CompactType A)
    (target : CompactType A → Prop)

/-- Vogan's inequality for one corresponding pair of types. The form
on the full Levi is fixed independently of the choice of block. -/
def FullLevi.Comparison (Γ : PairConjugation P) {d : ℕ}
    (ω : RationalRepresentation Y.ring (Fin d → ℂ)) : Prop :=
  ∀ (B : (inCoordinates (P := P) R X).InvariantHermitianForm Γ),
    B.toForm.Nondegenerate →
    (∃ v ∈ δ.isotypic (inCoordinates R X).coaction, 0 < (B.toForm v v).re) →
    ∀ θ, target θ → Y.compares R X B θ ω

/-- A factor of the almost spherical Levi correspondent with its original
ordered exponents. The Levi comparison is needed only for blocks of size
at least two. There is no comparison with the spherical factor in the data. -/
inductive FullLevi.Block (Y : FullLevi) (X : HC.{0} R.pair) (δ : CompactType A)
    (target : CompactType A → Prop) (Γ : PairConjugation P) (κ : FactorKind) {n : ℕ}
    (ν : Fin (n+1) → ℝ) (ho : Antitone ν) : Prop where
  | mk {A' l' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing l'] [LieAlgebra ℂ l']
      [FiniteDimensional ℂ l'] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')]
      {P' : GKCoordinates (ℂ ⊗[ℝ] A') l'} {Γ' : PairConjugation P'}
      (R' : P'.Presentation) (K : CompactRealization A')
      (hΓ : Γ'.coordinate = CoordinateConjugation.complexification A')
      (J : HC.{0} R'.pair) (H : (inCoordinates (P := P') R' J).InvariantHermitianForm Γ')
      (hJ : Simple J) (hH : H.toForm.Nondegenerate)
      (v : J.obj.V) (hfix : ∀ k, J.obj.compactAction k v = v) (hp : 0 < (H.toForm v v).re)
      (hχ : IsSphericalRow R' Γ' J ν κ)
      (small : 2 ≤ n+1 → ∃ τ : CompactType A',
        (∀ hs : ∀ i, ν i.rev = -ν i, SmallCoordinates R' Γ' J τ ⟨κ,n,ν,ho,hs⟩) ∧
        Y.OneFactor R' J H τ (Y.Comparison R X δ target Γ))

/-- The signature comparison with the spherical factor after the character
has been removed, with the normalization of Lemma 9.1. -/
theorem FullLevi.Block.transfer (dw : SphericalAdjointStatement)
    {κ : FactorKind} {n : ℕ} {ν : Fin (n+1) → ℝ} {ho : Antitone ν}
    (h : Y.Block R X δ target Γ κ ν ho) :
    ∃ hr : HasHermitianRow κ ν,
      2 ≤ n+1 →
      ∀ (B : (inCoordinates (P := P) R X).InvariantHermitianForm Γ),
        B.toForm.Nondegenerate →
        (∃ x ∈ δ.isotypic (inCoordinates R X).coaction, 0 < (B.toForm x x).re) →
        ∀ θ, target θ → VoganFactorTransfer R X B θ ⟨κ,n,ν,ho,hr.reversal ho⟩ := by
  cases h with
  | @mk A' l' _ _ _ _ _ _ P' Γ' R' K hΓ J H hJ hH v hfix hp hχ small =>
    have hn : H.toForm v v ≠ 0 := fun he ↦ by rw [he] at hp; simp at hp
    have hr : HasHermitianRow κ ν := .mk R' K hΓ J hJ H hH v hfix hn hχ
    refine ⟨hr, ?_⟩
    intro hn' B hB hpos θ hθ
    obtain ⟨τ,model,hfactor⟩ := small hn'
    let F : Factor := ⟨κ,n,ν,ho,hr.reversal ho⟩
    have hv : ∃ x, (∀ k, J.obj.compactAction k x = x) ∧ 0 < (H.toForm x x).re := ⟨v,hfix,hp⟩
    have coordinates : SmallCoordinates R' Γ' J τ F := model _
    cases hfactor with
    | @tensor W _ _ p _ χ ψ γ D w hw hwp T _ ht a ha prod ω twist cmp =>
      letI := finite_compact_copies Y.data ω Y.rep
      refine VoganFactorTransfer.of_levi R R' K hΓ J τ H hJ hH hv ?_
        Y.data Y.rep Y.form (Y.data.action ω) (cmp B hB hpos θ hθ)
        (γ := γ) (D := D) p (fun k ↦ χ (p k)) ψ T ht twist w hw hwp ha prod
      unfold SmallCoordinates at coordinates
      change (match F.kind with
        | .real => ResidualSphericalData R' Γ' J τ F 1 Matrix.transpose
        | .quaternionic => ResidualSphericalData R' Γ' J τ F 2 Matrix.adjugate
        | .complex _ => ComplexAdjointSigns R' J H τ F)
      cases he : F.kind <;> rw [he] at coordinates
      · exact coordinates
      · exact SphericalAdjointStatement.exponents R' Γ' J τ dw K hΓ H hJ hH hv F coordinates
      · exact coordinates

#print axioms FullLevi.Block.transfer
end SectionNine
end ClassicalFPP
