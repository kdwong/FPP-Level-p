import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.RationalHermitianAdjoint
import ClassicalFPP.HermitianMultiplicityTrace

noncomputable section

open TauCeti.Comodule WithConv
open scoped ComplexConjugate

namespace ClassicalFPP.RationalComodule

variable {B U V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [c : TauCeti.Comodule ℂ B U] [d : TauCeti.Comodule ℂ B V]

local instance : AddCommGroup (Hom ℂ B U V) := Module.addCommMonoidToAddCommGroup ℂ

/-- A nondegenerate invariant form induces a nondegenerate trace form on
the multiplicities of a finite-dimensional simple rational representation. -/
theorem multiplicityTrace_nondegenerate
    (hB : AlgebraicPointsSeparate B)
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral) (h₁ : integral (1 : B) = 1)
    (hU : Nontrivial U ∧ ∀ S : TauCeti.Subcomodule ℂ B U, S = ⊥ ∨ S = ⊤)
    (p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : b.SeparatingLeft)
    (F : Hom ℂ B U V →ₗ⋆[ℂ] Hom ℂ B U V →ₗ[ℂ] ℂ) (hF : F.IsSymm)
    (adj : Hom ℂ B U V → Hom ℂ B V U)
    (hAdj : ∀ m u v, p u (adj m v) = b (m u) v)
    (hTrace : ∀ m n, F m n = LinearMap.trace ℂ U ((adj m).toLinearMap.comp n.toLinearMap)) :
    F.Nondegenerate := by
  classical
  let : Nontrivial U := hU.1
  have hleft : F.SeparatingLeft := by
    intro m hm
    have hAdjZero : adj m = 0 := by
      by_contra hn
      let A := adj m
      have hRange : A.range = ⊤ := by
        rcases hU.2 A.range with hbot | htop
        · exfalso
          apply hn
          ext v
          have hv : A v ∈ A.range := Hom.mem_range.mpr ⟨v, rfl⟩
          rw [hbot] at hv
          exact TauCeti.Subcomodule.mem_bot.mp hv
        · exact htop
      have hsurj : Function.Surjective A.toLinearMap := by
        intro u
        apply Hom.mem_range.mp
        rw [hRange]
        exact TauCeti.Subcomodule.mem_top u
      obtain ⟨s, hs, he⟩ := CompactHecke.exists_colinear_section d c hB integral hIntegral h₁
        A.toLinearMap A.map_coact hsurj
      let n : Hom ℂ B U V := ⟨s, hs⟩
      have h := hm n
      rw [hTrace] at h
      change LinearMap.trace ℂ U (A.toLinearMap.comp s) = 0 at h
      rw [he, LinearMap.trace_id] at h
      exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := U)).ne') h
    ext u
    apply hb
    intro v
    rw [← hAdj, hAdjZero]
    simp
  exact ⟨hleft, fun m hm ↦ hleft m (fun n ↦ hF.eq_iff.mp (hm n))⟩

end ClassicalFPP.RationalComodule
