import SharedGK.Modules.Basic
import AlgebraicFPP.LinearTangentRelation

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionNine LieAlgebra
open ABPTV


variable {A B W : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing W] [HopfAlgebra ℝ W]
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {J V : Type} [Fintype J] [DecidableEq J] [Nonempty J] [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ V]
  (P : CartanPair A g) (M : MatrixRealization (ℂ ⊗[ℝ] g) J)
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) V) (b : Basis J ℂ V)
  (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] W)) (r : (ℂ ⊗[ℝ] B) →ₐc[ℂ] (ℂ ⊗[ℝ] W))
  (S : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] W)))
  (he : ∀ D, D ∈ S ↔ tangentMatrix d b (coordinateTangentMap r D) =
    M.φ (P.inclusion (coordinateTangentMap f D)))
local notation "𝕎" => ℂ ⊗[ℝ] W
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (𝕎)
local notation "d₀" => corestrictRationalComodule r.toCoalgHom d

include he in
/-- The covering differential determines the compact action on the
defining space in the same basis, before and after restriction. -/
theorem tangent_matrix_of_linear_cover {T : Type} [CommRing T] [HopfAlgebra ℝ T]
    (s : (ℂ ⊗[ℝ] W) →ₐc[ℂ] (ℂ ⊗[ℝ] T))
    (ht : ∀ E, coordinateTangentMap s E ∈ S)
    (h : ∃ p : Inflation A T, p.pullℂ = s.comp f ∧
      ∀ E, p.tangent E = coordinateTangentMap f (coordinateTangentMap s E)) :
    ∃ p : Inflation A T, p.pullℂ = s.comp f ∧
      ∀ E, tangentMatrix (corestrictRationalComodule s.toCoalgHom (d₀)) b E =
        M.φ ((p.upstairs P).inclusion E) := by
  obtain ⟨p,hp,hp'⟩ := h
  refine ⟨p,hp,fun E ↦ ?_⟩
  change _ = M.φ (P.inclusion (p.tangent E))
  rw [hp']
  have h₁ := restricted_differential s (d₀) E
  have h₂ := restricted_differential r d (coordinateTangentMap s E)
  exact (congrArg (LinearMap.toMatrix b b) (h₁.trans h₂)).trans
    ((he _).mp (ht E))

end ClassicalFPP.CompactFactor
