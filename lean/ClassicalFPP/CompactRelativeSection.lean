import ClassicalFPP.RelativeExteriorPair
import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.RelativeProjectedTrace

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : PairCoordinates B g) (Q : PairCoordinates B H)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "Aq" => g ⧸ H.toSubmodule
local notation "q" => H.toSubmodule.mkQ
local notation "Cq" => quotientAdjointComodule H P Q hi hB
private abbrev bracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap

local notation "b" => bracket (g := g)

include hinc hder in
/-- Normalized averaging supplies a rationally equivariant complement, on which the
trace of the projected bracket agrees with the ambient adjoint trace. -/
theorem exists_compactRelativeSection (hQ : Function.Surjective Q.inclusion)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l)
    (h₁ : l (1 : B) = 1) :
    ∃ s : Aq →ₗ[ℂ] g, (s.rTensor B).comp (Cq).coact = P.adjoint.coact.comp s ∧
      (q).comp s = LinearMap.id ∧
      ∀ x, LinearMap.trace ℂ Aq (projectedBracket q s b x) = LinearMap.trace ℂ g (b (s x)) := by
  have hq : ((q).rTensor B).comp P.adjoint.coact = (Cq).coact.comp q :=
    colinear_of_algebraicPoints hB (c := P.adjoint) (d := Cq) q
      (fun p x ↦ (atPoint_quotientAdjoint H P Q hi hB p x).symm)
  obtain ⟨s, hs, hps⟩ := CompactHecke.exists_colinear_section P.adjoint (Cq) hB l hl h₁
    q hq H.toSubmodule.mkQ_surjective
  refine ⟨s, hs, hps, trace_projectedBracket q s b (LinearMap.congr_fun hps) ?_⟩
  intro x y hy
  let z : H := ⟨y, H.toSubmodule.ker_mkQ.le (LinearMap.mem_ker.mpr hy)⟩
  obtain ⟨D, hD⟩ := hQ z
  letI := P.adjoint
  letI := Cq
  let S : Hom ℂ B Aq g := ⟨s, hs⟩
  have h := RationalComodule.differential_natural D S x
  change coactComponent (tangentFunctional B D) (s x) =
    s (coactComponent (tangentFunctional B D) x) at h
  rw [hder, ← show (Q.inclusion D : g) = P.inclusion D from DFunLike.congr_fun hinc D, hD] at h
  refine ⟨-coactComponent (tangentFunctional B D) x, ?_⟩
  change s (-coactComponent (tangentFunctional B D) x) = ⁅s x, y⁆
  rw [map_neg, ← h, lie_skew]

end ClassicalFPP.LieCochain
