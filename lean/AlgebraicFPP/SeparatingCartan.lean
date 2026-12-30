import AlgebraicFPP.SeparatingInfinitesimal
import AlgebraicFPP.Symplectic.FlowCenter

/-! Computing the character on the positive Cartan after an inner change of coordinates. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra InnerConjugacy
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {V K : Type*} [AddCommGroup V] [Module ℂ V]
  (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (a : K → V →ₗ[ℂ] V) (f : Module.Dual ℂ V)
  (C : PositiveCartan g) (ξ₀ : Module.Dual ℂ C.h)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Z" => Subalgebra.center ℂ (U g)
local notation "n₀" => positiveRootSubalgebra C.h C.positiveElement

theorem lift_center_inner (e : g ≃ₗ⁅ℂ⁆ g) (he : FixesCenter e) (z : Z) :
    ρ (d.comp e.toLieHom) z.val = ρ d z.val := by
  let E := TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e
  have hh : (ρ d).comp E.toAlgHom = ρ (d.comp e.toLieHom) := by
    apply (UniversalEnvelopingAlgebra.lift_unique ℂ _ _).mp
    funext X
    change ρ d (E (ι₀ X)) = d (e X)
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,UniversalEnvelopingAlgebra.lift_ι_apply]
  have hz : E z.val = z.val := congrArg Subtype.val (he z)
  rw [← hh,AlgHom.comp_apply]
  exact congrArg (ρ d) hz

/-- The inducing functional has weight $λ+ρ$ on the transported Cartan
and vanishes on the action of the transported positive radical. -/
theorem infinitesimal_character_of_inner_cartan
    (e : g ≃ₗ⁅ℂ⁆ g) (he : FixesCenter e)
    (hsep : ∀ v w, (∀ k, f (a k v) = f (a k w)) → v = w)
    (hcen : ∀ (z : Z) k v, a k (ρ d z.val v) = ρ d z.val (a k v))
    (hw : ∀ (X : C.h) v, f (d (e X.val) v) = (ξ₀+C.rho) X * f v)
    (hn : ∀ (X : n₀) v, f (d (e X.val) v) = 0) :
    HasInfinitesimalCharacter d (C.centralCharacter ξ₀) := by
  have hc (z : Z) (k : K) (v : V) :
      a k (ρ (d.comp e.toLieHom) z.val v) = ρ (d.comp e.toLieHom) z.val (a k v) := by
    rw [lift_center_inner d e he z,hcen]
  have h : HasInfinitesimalCharacter (d.comp e.toLieHom) (C.centralCharacter ξ₀) := by
    refine infinitesimal_character_of_separating_functional (d.comp e.toLieHom) a f
      C.h.incl (n₀).incl (ξ₀+C.rho) hsep hc hw hn _ ?_
    intro z
    refine ⟨C.oppositeProjection z,rfl,?_⟩
    exact (existsUnique_opposite_harishChandra_projection_positive
      C.h C.positiveElement C.regular).exists.choose_spec z
  intro z v
  rw [← lift_center_inner d e he z]
  exact h z v

end ClassicalFPP.ABPTV
