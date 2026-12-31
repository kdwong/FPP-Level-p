import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSmallParabolic
import AlgebraicFPP.PlaneRowAdjoint
import AlgebraicFPP.PlaneDiagonalStage

/-! The diagonal induction data for a linear summand of an orthogonal centralizer. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven LieAlgebra Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]



variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [L.Presentation] {Q : GKCoordinates E y} [Q.Presentation]
    {N : NormalizedData P M} {F : NormalizedData Q L}
    (R : DirectFactor y g) {i : m →ₗ⁅ℂ⁆ g} {j : x →ₗ⁅ℂ⁆ y} {H : g}
    (T : Graded N H i) (U : Graded F (R.embed H) j)

local notation "DN" => N.parabolicData
local notation "DF" => F.parabolicData

namespace DirectFactor



open scoped Matrix
open PlaneRotation ParityTensor
variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Θ : Matrix J J ℂ} (S : PairedFrame Θ ι)
    {D₀ : g →ₗ⁅ℂ⁆ Matrix ι ι ℂ} {D₁ : y →ₗ⁅ℂ⁆ Matrix J J ℂ}
    {c : TauCeti.Comodule ℂ A (ι → ℂ)} {d : TauCeti.Comodule ℂ E (J → ℂ)}

local notation "Gp" B:arg => WithConv (B →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f

def diagonal [FiniteDimensional ℂ g] [FiniteDimensional ℂ y]
    {φ : (Gp B) →* ℤˣ} {ψ : (Gp A) →* ℤˣ} {p : (Gp E) →* (Gp A)}
    (V : CompactDiagonal A E ψ p) (hv : ∀ j, V.q j = 1 → array d j = S.along (array c (p j)))
    (hs : ∀ k, ψ ((pt ((DN).compact.coordinate)) k) = φ k)
    (hp : ∀ z k, p z = (pt ((DN).compact.coordinate)) k → ∃ a, (pt ((DF).compact.coordinate)) a = z)
    (T : Graded N H i) (U : Graded F (R.embed H) j) (hP₀ : ColumnAction P D₀ c)
    (hQ₀ : ColumnAction Q D₁ d) (hi : Function.Injective D₁)
    (he : ∀ X, D₁ (R.embed X) = S.frame.gl (D₀ X))
    (hskew : ∀ D, (deriv c D)ᵀ = -deriv c D) :
    DiagonalStage N F φ ψ := by
  have h (z : Gp V.C) : array d ((pt V.b) z) = S.along (array c ((pt V.w) z)) := by
    obtain ⟨h₁,h₂⟩ := V.sect z
    rw [hv _ h₂,h₁]
  exact ⟨p,V,hs,hp,R.embed,R.small T U,
    S.row_tangent hP₀ hQ₀ V.w V.b R.embed hi he h V.points hskew,
    S.row_adjoint hP₀ hQ₀ V.w V.b R.embed hi he h,R.small_parabolic T U⟩

#print axioms diagonal
end DirectFactor
end ClassicalFPP.OrdinaryGrading
