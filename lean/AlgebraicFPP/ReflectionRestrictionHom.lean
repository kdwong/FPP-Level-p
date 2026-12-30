import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionCosets
import ClassicalFPP.SectionNineTwist

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ABPTV.ReflectionCosets
open SectionNine
variable {K J : Type} [Group K] [Group J] {i : K →* J} (C : ReflectionCosets i)
  {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ J U} {σ : Representation ℂ J V} {τ : Representation ℂ J W}

private theorem twice (σ : Representation ℂ J V) (v : V) : σ C.r (σ C.r v) = v := by
  change σ C.r (σ C.r v) = v
  rw [← Module.End.mul_apply,← map_mul,C.square,map_one]
  rfl

/-- A nonzero map intertwining the index-two subgroup gives a nonzero
map intertwining the full group, after at most one determinant twist. -/
theorem extension_of_intertwiner (t : Twisted C.det ρ τ)
    (b : U →ₗ[ℂ] V) (hb : b ≠ 0) (h : ∀ k u, b (ρ (i k) u) = σ (i k) (b u)) :
    (∃ a : ρ.IntertwiningMap σ, a.toLinearMap ≠ 0) ∨
    (∃ a : τ.IntertwiningMap σ, a.toLinearMap ≠ 0) := by
  let F := b + (σ C.r).comp (b.comp (ρ C.r))
  have eq (u) : F u = b u + σ C.r (b (ρ C.r u)) := rfl
  by_cases hF : F = 0
  · right
    have hr (u) : b (ρ C.r u) = -σ C.r (b u) := by
      have e := eq (ρ C.r u)
      rw [hF,LinearMap.zero_apply,C.twice] at e
      exact eq_neg_of_add_eq_zero_left e.symm
    have hb' (j : J) u : b (ρ j u) = C.det j • σ j (b u) := by
      rcases C.either j with ⟨k,rfl⟩|⟨k,rfl⟩
      · rw [C.positive,one_smul,h]
      · rw [map_mul,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,h,
          hr,map_neg,C.positive,C.negative,one_mul,neg_smul,one_smul]
    let D := b.comp t.e.symm.toLinearMap
    refine ⟨⟨D,fun j ↦ LinearMap.ext fun v ↦ ?_⟩,?_⟩
    · obtain ⟨u,rfl⟩ := t.e.surjective v
      change b (t.e.symm (τ j (t.e u))) = σ j (b (t.e.symm (t.e u)))
      have he := congrArg b (t.e.symm_apply_apply (ρ j u))
      rw [t.relation,map_smul,map_smul,hb'] at he
      rw [t.e.symm_apply_apply]
      rcases C.signs j with hj|hj
      · simpa only [hj,one_smul] using he
      · simpa only [hj,neg_smul,one_smul,neg_inj] using he
    · intro hz
      apply hb
      apply LinearMap.ext
      intro u
      have e : b (t.e.symm (t.e u)) = 0 := LinearMap.congr_fun (show D = 0 from hz) (t.e u)
      exact (congrArg b (t.e.symm_apply_apply u)).symm.trans e
  left
  have hK (k : K) (u : U) : F (ρ (i k) u) = σ (i k) (F u) := by
    obtain ⟨l,hl⟩ := C.conjugate k
    have hl' : C.r * i l = i k * C.r := by
      calc
        _ = C.r * (i l * C.r) * C.r := by rw [mul_assoc C.r, mul_assoc,C.square,mul_one]
        _ = _ := by rw [← hl,← mul_assoc,C.square,one_mul]
    rw [eq,eq,h,map_add,← Module.End.mul_apply,← map_mul,hl,map_mul,
      Module.End.mul_apply,h,← Module.End.mul_apply,← map_mul,hl',map_mul,Module.End.mul_apply]
  have hR (u : U) : F (ρ C.r u) = σ C.r (F u) := by
    rw [eq,eq,map_add,C.twice,C.twice,add_comm]
  refine ⟨⟨F,fun j ↦ LinearMap.ext fun u ↦ ?_⟩,hF⟩
  change F (ρ j u) = σ j (F u)
  rcases C.either j with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact hK k u
  · rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hK,hR]

theorem iso_or_twist [ρ.IsIrreducible] [σ.IsIrreducible] [τ.IsIrreducible]
    (t : Twisted C.det ρ τ) (b : U →ₗ[ℂ] V) (hb : b ≠ 0)
    (h : ∀ k u, b (ρ (i k) u) = σ (i k) (b u)) :
    Nonempty (ρ.Equiv σ) ∨ Nonempty (τ.Equiv σ) := by
  rcases C.extension_of_intertwiner t b hb h with ⟨f,hf⟩|⟨f,hf⟩
  · exact Or.inl ⟨f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right
      fun he ↦ hf (congrArg Representation.IntertwiningMap.toLinearMap he))⟩
  · exact Or.inr ⟨f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right
      fun he ↦ hf (congrArg Representation.IntertwiningMap.toLinearMap he))⟩

end ClassicalFPP.ABPTV.ReflectionCosets
