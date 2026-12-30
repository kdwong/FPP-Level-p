import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneSubquotient
import ClassicalFPP.SelectedSubquotientExactSequence
import AlgebraicFPP.RealOppositePlaneWeight

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices

variable (M : Matrices D (m+1) false)


open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

variable [R : P.pairCoordinates.Presentation]

/-- The two orientations are allowed in the restriction of the inducing
series. Exactness suffices, without a choice of splitting. -/
def IsPairedPlaneSubquotient (ℓ : Fin (m+1) → ℕ) (X : GK.{0} R.pair) : Prop :=
  ∃ E : ShortComplex (GK.{0} R.pair), E.Exact ∧
    M.IsPlaneSubquotient (R := R) ℓ E.X₁ ∧
    M.otherOrientation.IsPlaneSubquotient (R := R) ℓ E.X₃ ∧ X.IsSubquotient E.X₂

theorem IsPlaneSubquotient.of_subquotient
    {M : Matrices D (m+1) false} {ℓ : Fin (m+1) → ℕ} {X Y : GK.{0} R.pair}
    (hy : M.IsPlaneSubquotient (R := R) ℓ Y)
    (hx : Representations.IsIrreducible (P := P.pairCoordinates) (R := R) X) (hs : Representations.IsSubquotient (P := P.pairCoordinates) X Y) :
    M.IsPlaneSubquotient (R := R) ℓ X := by
  obtain ⟨B,l,cB,dB,cl,dl,L,rL,N,χ,Z,e,hle,hspan,hact,U,i,q,hi,hq⟩ := hy
  obtain ⟨V,j,f,hj,hf⟩ :=
    Representations.IsSubquotient.of_surjective_morphism (P := P.pairCoordinates) hs hx q (GK.surjective q)
  letI : Mono j := GK.mono_of_injective j hj
  exact ⟨B,l,cB,dB,cl,dl,L,rL,N,χ,Z,e,hle,hspan,hact,V,j ≫ i,f,inferInstance,GK.epi_of_surjective f hf⟩

theorem IsPairedPlaneSubquotient.cases_of_simple
    {M : Matrices D (m+1) false} {ℓ : Fin (m+1) → ℕ} {X : GK.{0} R.pair}
    (h : M.IsPairedPlaneSubquotient (R := R) ℓ X)
    (hx : Representations.IsIrreducible (P := P.pairCoordinates) (R := R) X) :
    M.IsPlaneSubquotient (R := R) ℓ X ∨
      M.otherOrientation.IsPlaneSubquotient (R := R) ℓ X := by
  obtain ⟨E,he,hy,hz,V,i,q,hi,hq⟩ := h
  have hs : Representations.IsSubquotient (P := P.pairCoordinates) X E.X₂ :=
    ⟨V,i,q,GK.injective i,GK.surjective q⟩
  rcases Representations.IsSubquotient.of_exact (P := P.pairCoordinates) hx E he hs with hy'|hz'
  · exact Or.inl (hy.of_subquotient hx hy')
  · exact Or.inr (hz.of_subquotient hx hz')

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
