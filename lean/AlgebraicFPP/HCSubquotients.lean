import AlgebraicFPP.HCObject
import ClassicalFPP.HarishChandraSubquotients

/-! Stable subspaces and quotients inside the Harish–Chandra subcategory. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open Representations
universe u
variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} (R : P.Presentation) (X : HC.{u} R.pair)
local notation "M" => inCoordinates (P := P) R X

/-- The given joint action on a stable subspace is Harish–Chandra. -/
def submodule (S : (M).StableSubmodule) : HC.{u} R.pair := by
  let i := ofMap S.inclusion S.inclusion_intertwines
  have : Mono i := mono_of_injective i (fun _ _ h ↦ Subtype.ext h)
  exact ⟨S.asGK, (Langlands.HarishChandra.harishChandra _).prop_of_mono i X.property⟩

/-- The quotient action is Harish–Chandra on the usual vector-space quotient. -/
def quotient (S : (M).StableSubmodule) : HC.{u} R.pair := by
  let q := ofMap S.projection S.projection_intertwines
  have : Epi q := epi_of_surjective q (by
    let _ := (M).coaction
    exact S.carrier.carrier.mkQ_surjective)
  exact ⟨S.quotientGK, (Langlands.HarishChandra.harishChandra _).prop_of_epi q X.property⟩

variable {X} {Y : HC.{u} R.pair} (f : X ⟶ Y)

private theorem linear_intertwines :
    (inCoordinates (P := P) R X).Intertwines (inCoordinates (P := P) R Y) (GK.linear f.hom) :=
  morphism_intertwines (X := inCoordinates (P := P) R X) (Y := inCoordinates (P := P) R Y) f.hom

/-- The kernel of a morphism, with the restricted joint action. -/
abbrev kernel : HC.{u} R.pair :=
  submodule (P := P) R X (stableKernel (linear_intertwines (P := P) R f))

/-- The image of a morphism, with the restricted joint action. -/
abbrev image : HC.{u} R.pair :=
  submodule (P := P) R Y (stableImage (linear_intertwines (P := P) R f))

/-- The cokernel, with the induced action on the quotient by the image. -/
abbrev cokernel : HC.{u} R.pair :=
  quotient (P := P) R Y (stableImage (linear_intertwines (P := P) R f))

end ClassicalFPP.ABPTV
