import ClassicalFPP.RelativePairCochainFiltration
import ClassicalFPP.TransverseCochainKernel

noncomputable section

open CategoryTheory TauCeti.Comodule

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : RationalComodule.AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (Y : Representations.{u} P)

local notation "C" => relativePairCochains H P Q hP hi hB hinc hder Y

set_option backward.isDefEq.respectTransparency false in
/-- A relative cochain vanishes whenever one argument belongs to the relative Lie subalgebra. -/
theorem relativePairCochain_horizontal {n : ℕ} (f : C n) (v : Fin n → g)
    (k : Fin n) (hk : v k ∈ H) : f.val v = 0 := by
  obtain ⟨F, rfl⟩ := (relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y n).surjective f
  let _ := (relativeExteriorGKModule H P Q hP hi hB hinc hder n).coaction
  let _ := Y.coaction
  change F.toLinearMap (exteriorPower.ιMulti ℂ n (fun j ↦ H.toSubmodule.mkQ (v j))) = 0
  rw [(exteriorPower.ιMulti ℂ n).map_coord_zero k
    ((Submodule.Quotient.mk_eq_zero H.toSubmodule).mpr hk)]
  exact F.toLinearMap.map_zero

variable {N : Type*} [AddCommGroup N] [Module ℂ N]

/-- The mixed restriction of a relative cochain detects its next transverse filtration term
when the first block complements the relative subalgebra in the filtered subalgebra. -/
theorem relativePairCochain_mem_next_filtration_iff
    (L : LieSubalgebra ℂ g) (i : N →ₗ[ℂ] L) (r : L →ₗ[ℂ] N)
    (hr : ∀ x : L, (x : g) - (i (r x) : g) ∈ H)
    (s : (g ⧸ L.toSubmodule) →ₗ[ℂ] g) (hs : ∀ y, L.toSubmodule.mkQ (s y) = y)
    {a c : ℕ} (f : C (a + c))
    (hf : f ∈ relativePairCochainFiltration H P Q hP hi hB hinc hder Y L (a + c) c) :
    f ∈ relativePairCochainFiltration H P Q hP hi hB hinc hder Y L (a + c) (c + 1) ↔
      mixedCochainRestriction (L.incl.toLinearMap.comp i) s a c f.val = 0 :=
  mem_next_transverseCochainFiltration_iff_of_horizontal H.toSubmodule L.toSubmodule
    i r hr s hs hf (relativePairCochain_horizontal H P Q hP hi hB hinc hder Y f)

end ClassicalFPP.LieCochain
