import SharedGK.Modules.Basic
import AlgebraicFPP.RealCoordinateRestriction
import AlgebraicFPP.CompactCoverInflation
import AlgebraicFPP.CompactQuotientRealization
import ClassicalFPP.PairCoordinateTransport

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000
set_option maxRecDepth 2600

namespace ClassicalFPP.ABPTV.Inflation
open RationalComodule WithConv

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    (P : CartanPair A g) (Q : CartanPair B g)

local notation "Ac" => ℂ ⊗[ℝ] A
local notation "Bc" => ℂ ⊗[ℝ] B
local notation "gc" => ℂ ⊗[ℝ] g

/-- The compatibility required of a compact covering on real points.
Both Lie algebras are written using the same differential coordinates. -/
def PreservesAdjoint (f : A →ₐc[ℝ] B) : Prop :=
  ∀ (k : B →ₐ[ℝ] ℝ) (v : ℂ ⊗[ℝ] g),
    atPoint (complexPoint B k) Q.adjoint v =
    atPoint (complexPoint A (k.comp f.toAlgHom)) P.adjoint v

/-- The real points of a compact realization separate the matrix
coefficients of the two adjoint actions. -/
theorem of_real_points (K : CompactRealization B) (f : A →ₐc[ℝ] B)
    (hf : Function.Injective f) (hθ : Q.theta = P.theta) (h : PreservesAdjoint P Q f) :
    ∃ p : Inflation A B, p.pull = f ∧ p.upstairs P = Q := by
  apply of_adjoint P Q f hf hθ
  let φ := Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) f
  apply TauCeti.Comodule.ext
  apply LinearMap.ext
  intro v
  apply tensor_eq_of_separatingPoints (fun k ↦ complexPoint B (K.point k).ofConv) K.separating
  intro k
  let y := (K.point k).ofConv
  have he : (complexPoint B y).comp φ.toAlgHom = complexPoint A (y.comp f.toAlgHom) := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro a
    rfl
  have hp := SectionFour.pairCoordinate_corestrict_atPoint φ P.adjoint (complexPoint B y) v
  rw [he] at hp
  exact (h y v).trans hp.symm

/-- A covering of compact groups is surjective on real points, hence
its map on coordinate rings is injective. -/
theorem injective_of_onto (K : CompactRealization A) (f : A →ₐc[ℝ] B)
    (h : ∀ k : A →ₐ[ℝ] ℝ, ∃ t : B →ₐ[ℝ] ℝ, t.comp f.toAlgHom = k) :
    Function.Injective f := by
  intro x y hxy
  apply InvariantDifferentials.scalar_injective A
  apply K.separating
  intro k
  obtain ⟨t,ht⟩ := h (K.point k).ofConv
  change complexPoint A (K.point k).ofConv ((1 : ℂ) ⊗ₜ[ℝ] x) =
    complexPoint A (K.point k).ofConv ((1 : ℂ) ⊗ₜ[ℝ] y)
  rw [← ht,complexPoint_tmul,complexPoint_tmul,AlgHom.comp_apply,AlgHom.comp_apply]
  exact congrArg (fun z ↦ (1 : ℂ) * (t z : ℂ)) hxy

end ClassicalFPP.ABPTV.Inflation
