import AlgebraicFPP.SphericalIndexScale

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

open SectionFour
variable {Γ : PairConjugation P} {J : HC.{0} R.pair} {U : CompactType A}

variable {B k : Type} [CommRing B] [HopfAlgebra ℝ B] [LieRing k] [LieAlgebra ℂ k]
    {P₀ : GKCoordinates (ℂ ⊗[ℝ] B) k} {R₀ : P₀.Presentation}
    {Γ₀ : PairConjugation P₀} {Z : HC.{0} R₀.pair} {θ : CompactType B}


/-- The comparison for the spherical factor in Proposition 9.2 follows
from the index inequality for the original invariant forms. -/
theorem IndexComparison.of_spherical
    {H : (inCoordinates (P := P₀) R₀ Z).InvariantHermitianForm Γ₀}
    (F : Factor) (hd : d = F.kind.dimension)
    (M : SphericalComparison R Γ J U τ F.ν d)
    (G : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    {c : ℝ} (he : M.form = pairFormRealScale G c)
    (hpos : ∀ u ∈ U.isotypic (inCoordinates R J).coaction, 0 ≤ (G.toForm u u).re)
    (hv : ∀ r, NegativeIndexAtLeast G.toForm J.obj.compactAction (R.action τ.action) r →
      NegativeIndexAtLeast H.toForm Z.obj.compactAction (R₀.action θ.action) r) :
    IndexComparison R₀ Z H θ F := by
  subst d
  exact .mk R J U τ M fun r h ↦ hv r (M.transfer_index G he hpos h)

/-- When a distinguished character has been removed from the
inducing module, restoration uses only its action on compact types
and the positive proportionality of the two forms. -/
theorem IndexComparison.of_spherical_twist
    {H : (inCoordinates (P := P₀) R₀ Z).InvariantHermitianForm Γ₀}
    (F : Factor) (hd : d = F.kind.dimension)
    (M : SphericalComparison R Γ J U τ F.ν d)
    (G : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    {c : ℝ} (he : M.form = pairFormRealScale G c)
    (hpos : ∀ u ∈ U.isotypic (inCoordinates R J).coaction, 0 ≤ (G.toForm u u).re)
    {J' : HC.{0} R.pair} (b : (inCoordinates (P := P) R J').InvariantHermitianForm Γ)
    {χ : R.K → ℂ} (e : Twisted χ J'.obj.compactAction J.obj.compactAction)
    (σ : Representation ℂ R.K (Fin τ.dim → ℂ))
    (hσ : ∀ k x, σ k x = χ k • R.action τ.action k x)
    {a : ℝ} (ha : 0 < a)
    (h : ∀ w : J.obj.V, (b.toForm (e.e.symm w) (e.e.symm w)).re = a * (G.toForm w w).re)
    (hv : ∀ r, NegativeIndexAtLeast b.toForm J'.obj.compactAction σ r →
      NegativeIndexAtLeast H.toForm Z.obj.compactAction (R₀.action θ.action) r) :
    IndexComparison R₀ Z H θ F :=
  .of_spherical F hd M G he hpos fun r hr ↦ hv r (e.negativeIndex hσ ha h hr)

end SectionNine
end ClassicalFPP
