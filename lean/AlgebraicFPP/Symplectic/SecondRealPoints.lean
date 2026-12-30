import AlgebraicFPP.Symplectic.LeviProductCoordinates
import ClassicalFPP.SectionFiveResidualTransfer
import ClassicalFPP.SectionTenRegularForm

/-! Real compact points on a direct factor of a Levi subgroup. -/

noncomputable section

open Langlands.HarishChandra Langlands.RealCoveringGroups
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionThree

open SectionFour


variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [R₁ : P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [R₂ : P₂.Presentation]

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Pprod" => productPairCoordinates P₁ P₂

namespace LeviProductCoordinates
variable {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  (E : LeviProductCoordinates Γ γ₁ γ₂)

open ABPTV SectionTen
local notation "pr" => E.coordinates.symm.toBialgHom.comp (productCoordinateInr A₁ A₂)

theorem second_real (p : Points B) (hp : Γ.coordinate.point p = p) :
    γ₂.coordinate.point (pointPullback (pr) p) = pointPullback (pr) p := by
  let q := pointPullback (C := (Bprod)) (D := B) E.coordinates.symm.toBialgHom p
  have h (x : Bprod) :
      Γ.coordinate.equiv (E.coordinates.symm x) =
        E.coordinates.symm (E.conjugation.coordinate.equiv x) := by
    apply E.coordinates.injective
    change E.coordinates (Γ.coordinate.equiv (E.coordinates.symm x)) =
      E.coordinates (E.coordinates.symm (E.conjugation.coordinate.equiv x))
    rw [E.compact_conjugation,E.coordinates.apply_symm_apply,E.coordinates.apply_symm_apply]
  have he : E.conjugation.coordinate.point q = q :=
    (conjugate_restriction E.conjugation.coordinate Γ.coordinate
      E.coordinates.symm.toBialgHom h p).trans (congrArg _ hp)
  let t := productPointEquiv A₁ A₂
  have hd := E.product_conjugation.point (t q).1 (t q).2
  change E.conjugation.coordinate.point (t.symm (t q)) =
    t.symm (γ₁.coordinate.point (t q).1,γ₂.coordinate.point (t q).2) at hd
  rw [t.symm_apply_apply,he] at hd
  have hv := congrArg t hd
  rw [t.apply_symm_apply] at hv
  exact congrArg Prod.snd hv.symm

include E in
/-- Projecting a compact family of separating real points onto a
factor preserves compactness, reality and separation. -/
theorem compact_second {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] (p : K →* Points B)
    (hc : ∀ a, Continuous fun k ↦ (p k).ofConv a)
    (hs : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hf : ∀ k, Γ.coordinate.point (p k) = p k) :
    SectionFive.CompactRealization γ₂ := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let u := (pointPullback (pr) (F := ℂ)).comp p
  refine .mk u ?_ (fun a ↦ hc ((pr) a)) fun k ↦ E.second_real (p k) (hf k)
  intro a b he
  have hi : Function.Injective (productCoordinateInr A₁ A₂) := by
    have h : Function.LeftInverse (productCoordinateSnd A₁ A₂) (productCoordinateInr A₁ A₂) :=
      fun z ↦ DFunLike.congr_fun (productCoordinateSnd_inr A₁ A₂) z
    exact h.injective
  exact hi (E.coordinates.symm.injective (hs ((pr) a) ((pr) b) he))

end LeviProductCoordinates
end ClassicalFPP.SectionThree
