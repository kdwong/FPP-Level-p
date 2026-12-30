import AlgebraicFPP.Symplectic.PolarRestriction

/-! Invariance of the infinitesimal character of a subalgebra. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := g)

variable (κ : g ≃ₗ⁅ℂ⁆ g) (T : g)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ W) (v : W) (p : W →ₗ[ℂ] V)

/-- An element and its transform act by a common scalar on the
generating vector and on the projection defining the coefficient. -/
def commonScalars : Submodule ℂ g where
  carrier := {A | ∃ c : ℂ, d A v = c • v ∧ (∀ w, p (d A w) = c • p w) ∧
    d (κ A) v = c • v ∧ ∀ w, p (d (κ A) w) = c • p w}
  add_mem' := by
    rintro X Y ⟨a,hx,hx',hk,hk'⟩ ⟨b,hy,hy',hl,hl'⟩
    refine ⟨a+b,?_,?_,?_,?_⟩ <;> simp [map_add,add_smul,hx,hy,hx',hy',hk,hl,hk',hl']
  zero_mem' := by exact ⟨0,by simp⟩
  smul_mem' := by
    rintro a X ⟨c,hx,hx',hk,hk'⟩
    refine ⟨a*c,?_,?_,?_,?_⟩ <;> simp [map_smul,mul_smul,hx,hx',hk,hk']

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (j : L →ₗ⁅ℂ⁆ g) (e : L ≃ₗ⁅ℂ⁆ L)
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "uMap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
local notation "i" => TauCeti.UniversalEnvelopingAlgebra.map ℂ j

theorem intertwines (he : ∀ X : L, κ (j X) = j (e X))
    (u : UniversalEnvelopingAlgebra ℂ L) : uMap κ (i u) = i (uMap e u) := by
  have h : ((uMap κ).toAlgHom.comp (i)) = (i).comp (uMap e).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change uMap κ (i (ι₀ X)) = i (uMap e (ι₀ X))
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,TauCeti.UniversalEnvelopingAlgebra.map_ι]
    exact congrArg (ι₀) (he X)
  exact DFunLike.congr_fun h u

/-- The compact type and a single transverse element suffice to
test the character on the entire centre of a stable subalgebra. -/
theorem character_fixed [Module.Finite ℂ g] (hne : p v ≠ 0)
    (ht : Transverse κ T (commonScalars κ d v p))
    (he : ∀ X : L, κ (j X) = j (e X))
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter (d.comp j) χ) :
    χ.comp (envelopingCenterMapOfLieEquiv e) = χ := by
  let π := UniversalEnvelopingAlgebra.lift ℂ d
  let F : U →ₗ[ℂ] V :=
    { toFun := fun u ↦ p (π u v)
      map_add' := by intro u w; rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro t u
        rw [map_smul,LinearMap.smul_apply,map_smul]
        rfl }
  have hs (A : g) (hA : A ∈ commonScalars κ d v p) :
      ∃ c : ℂ, ∀ u : U, F (ι A * u) = c • F u ∧ F (u * ι A) = c • F u ∧
      F (ι (κ A) * u) = c • F u ∧ F (u * ι (κ A)) = c • F u := by
    obtain ⟨c,hv,hp,hv',hp'⟩ := hA
    refine ⟨c,fun u ↦ ?_⟩
    have hF (a : U) : F a = p (UniversalEnvelopingAlgebra.lift ℂ d a v) := rfl
    simp only [hF,map_mul,Module.End.mul_apply,UniversalEnvelopingAlgebra.lift_ι_apply,
      hv,hp,hv',hp',map_smul,and_self]
  have hz (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
      F (i z.val) = χ z • p v := by
    have hl : UniversalEnvelopingAlgebra.lift ℂ (d.comp j) = π.comp (i) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      simp only [π, LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
        TauCeti.UniversalEnvelopingAlgebra.map_ι,UniversalEnvelopingAlgebra.lift_ι_apply]
    have hh := hχ z v
    rw [hl, AlgHom.comp_apply] at hh
    change p (π (i z.val) v) = _
    rw [hh,map_smul]
  apply AlgHom.ext
  intro z
  have ha := invariant κ T ht F hs (i z.val)
  rw [intertwines κ j e he] at ha
  change F (i (envelopingCenterMapOfLieEquiv e z).val) = F (i z.val) at ha
  rw [hz,hz] at ha
  exact smul_left_injective ℂ hne ha

end ClassicalFPP.PolarRestriction
