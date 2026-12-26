import ClassicalFPP.SectionSixKernelDescent
import ClassicalFPP.InflatedHarishChandra

/-! Descent of nongenuine Harish--Chandra modules on the original vector space. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g} {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A
local notation "D" => ℂ ⊗[ℝ] B

variable (φ : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B)) (hφ : Function.Injective φ)
  (e : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) ≃ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (he : ∀ T, (tangentFunctional (ℂ ⊗[ℝ] B) T).comp φ.toCoalgHom.toLinearMap =
    tangentFunctional (ℂ ⊗[ℝ] A) (e T))

include hφ in
private theorem finiteMultiplicities_down (d : RationalRepresentation A V)
    (h : HasFiniteMultiplicities (corestrictRationalComodule φ.toCoalgHom d)) :
    HasFiniteMultiplicities d := by
  let _ := d
  let _ := corestrictRationalComodule φ.toCoalgHom d
  intro n c hs
  let _ := c
  let _ := corestrictRationalComodule φ.toCoalgHom c
  let τ : CompactType A := ⟨n, c, hs⟩
  let σ := corestrictCompactType φ.toCoalgHom hφ τ
  let : Module.Finite ℂ (Hom ℂ D (Fin n → ℂ) V) := h n σ.action σ.simple
  exact Module.Finite.equiv (corestrictHomEquiv_of_injective φ.toCoalgHom hφ c d).symm

include hφ in
/-- If the kernel acts trivially, the given Harish--Chandra module
is the inflation of a module for the quotient. In particular the Lie
action on every vector is unchanged. -/
theorem nongenuine_descends
    (hq : QuotientCoordinates φ)
    (X : HarishChandraAction (inflatedCartanPair P φ e he) V)
    (hk : ∀ k : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ),
      WithConv.toConv (k.ofConv.comp φ.toAlgHom) = 1 →
      ∀ v, atPoint k.ofConv X.compactAction v = v) :
    ∃ Y : HarishChandraAction P V, inflatedHarishChandraAction φ hφ e he Y = X := by
  obtain ⟨c, ρ, hX⟩ := X
  obtain ⟨heq, hc, hfg⟩ := (PairCoordinates.harishChandra_iff _ _ _).mp hX
  obtain ⟨hl, ha⟩ := (PairCoordinates.compatible_iff _ _ _).mp heq
  obtain ⟨d, rfl⟩ := descends_of_kernel φ hφ hq c hk
  let _ := d
  let _ := corestrictRationalComodule φ.toCoalgHom d
  let _ := P.adjoint
  let _ := corestrictRationalComodule φ.toCoalgHom P.adjoint
  let Y : HarishChandraAction P V :=
    { compactAction := d
      lieAction := ρ
      harishChandra := by
        refine (PairCoordinates.harishChandra_iff _ _ _).mpr
          ⟨(PairCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · intro T
          obtain ⟨S, rfl⟩ := e.surjective T
          apply LinearMap.ext
          intro v
          have h := corestrict_coactComponent φ.toCoalgHom d (tangentFunctional D S) v
          rw [he S] at h
          exact (LinearMap.congr_fun (hl S) v).trans h
        · let _ := tensor ℂ D 𝔤 V
          obtain ⟨F, hF⟩ := ha
          let t := tensor ℂ C 𝔤 V
          let _ := t
          refine ⟨⟨F.toLinearMap, ?_⟩, hF⟩
          apply (corestrict_colinear_iff φ.toCoalgHom hφ t d F.toLinearMap).mp
          rw [corestrict_tensor_eq φ P.adjoint d]
          exact F.map_coact
        · exact finiteMultiplicities_down φ hφ d hc
        · exact hfg }
  exact ⟨Y, rfl⟩

end ClassicalFPP.SectionSix
