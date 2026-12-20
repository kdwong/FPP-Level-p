import ClassicalFPP.ConjugateExteriorPower

noncomputable section

namespace ClassicalFPP

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Exterior conjugation commutes with intertwining linear endomorphisms. -/
theorem conjugateExteriorMap_natural (f : U →ₗ⋆[ℂ] V)
    (a : Module.End ℂ U) (b : Module.End ℂ V)
    (h : ∀ u, f (a u) = b (f u)) (n : ℕ) (w : ⋀[ℂ]^n U) :
    conjugateExteriorMap f n (exteriorPower.map n a w) =
      exteriorPower.map n b (conjugateExteriorMap f n w) := by
  have he : (conjugateExteriorMap f n).comp (exteriorPower.map n a) =
      (exteriorPower.map n b).comp (conjugateExteriorMap f n) := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ n U)
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, conjugateExteriorMap_ιMulti]
    congr 1
    funext i
    exact h (v i)
  exact LinearMap.congr_fun he w

/-- An involutive conjugation remains involutive on every exterior power. -/
theorem conjugateExteriorMap_involutive (f : U →ₗ⋆[ℂ] U)
    (hf : Function.Involutive f) (n : ℕ) :
    Function.Involutive (conjugateExteriorMap f n) := by
  have he : f.comp f = LinearMap.id := LinearMap.ext hf
  intro w
  have h := LinearMap.congr_fun (conjugateExteriorMap_comp f f n) w
  rw [he, exteriorPower.map_id] at h
  exact h

end ClassicalFPP
