import AlgebraicFPP.SphericalReciprocity
import ClassicalFPP.RationalPointSeparation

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


namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair}
local notation "B₀" => ℂ ⊗[ℝ] A

open TauCeti.Comodule

local notation "c₀" => TauCeti.Comodule.instSelf (R := ℂ) (C := ℂ ⊗[ℝ] A)

theorem regular_point (k g : R.K) (a : B₀) :
    R.point k (atPoint (R.point g) (c₀) a) = R.point (k*g) a := by
  have h := regular_atPoint_eval (R.pointsEquiv g) (R.pointsEquiv k) a
  rw [← map_mul] at h
  exact h

/-- The regular functions on the compact homogeneous space, with the
right regular coaction. -/
def functions (R : P.Presentation) (M : Subgroup R.K) :
    TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] A) :=
  subcomoduleOfAlgebraicPoints R.separates (c₀) (leftInvariantFunctions R M) (by
    intro p a ha
    obtain ⟨g,rfl⟩ := R.point_surjective p
    intro m hm k
    rw [regular_point,regular_point,mul_assoc]
    exact ha m hm (k*g))

theorem translation (k g : R.K) (f : functions R M) :
    R.point k (R.action (functions R M).instComodule g f).val = R.point (k*g) f.val := by
  let S := functions R M
  have he : S.subtype.toLinearMap.rTensor (B₀) ∘ₗ S.instComodule.coact =
      (c₀).coact ∘ₗ S.subtype.toLinearMap := by
    ext1 x
    exact S.subtype.map_coact_apply x
  have h := atPoint_natural (R.point g) (d := (c₀)) (c := S.instComodule)
    S.subtype.toLinearMap he f
  rw [R.action_apply]
  exact (congrArg (R.point k) h.symm).trans (regular_point _ _ _)

theorem functions_ext {x y : functions R M}
    (h : ∀ k, R.point k x.val = R.point k y.val) : x = y := by
  apply Subtype.ext
  apply R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  exact h k

def atIdentity (R : P.Presentation) (M : Subgroup R.K) :
    Module.Dual ℂ (functions R M) :=
  (R.point 1).toLinearMap.comp (functions R M).toSubmodule.subtype

theorem atIdentity_translate (g : R.K) (f : functions R M) :
    atIdentity R M (R.action (functions R M).instComodule g f) = R.point g f.val := by
  have h := translation 1 g f
  rw [one_mul] at h
  exact h

theorem atIdentity_invariant (m : R.K) (hm : m ∈ M) (f : functions R M) :
    atIdentity R M (R.action (functions R M).instComodule m f) = atIdentity R M f := by
  rw [atIdentity_translate]
  have h : f.val ∈ leftInvariantFunctions R M := f.property
  change R.point m f.val = R.point 1 f.val
  simpa only [mul_one] using h m hm 1

end CompactInduction
end SectionNine
end ClassicalFPP
