import ClassicalFPP.BottomLayerApplications
import ClassicalFPP.SectionFourNativeGap

/-! The type C gap on the chosen full Cartan and its selected Levi parameter. -/

noncomputable section
open Module LieAlgebra ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFive

variable {A B g V ι : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
  {P : CartanPair A g} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {C : BottomLayerCartan D Q} {X : HarishChandraAction P V} (I : BottomLayerInput C X)
  (h23 : Theorem23Statement P) (b : Basis ι ℂ (Module.Dual ℂ Q.C.h))

local notation "ψ" => (I.selectedLevi h23).parameter + Q.rhoU

def selectedCoordinates (i : ι) : ℝ := (b.repr (ψ) i).re

/-- A simple root violating the unit bound separates the absolute values
of the shifted parameter of the selected Levi, in the specified basis. -/
theorem selected_absolute_gap (hr : Set.range Q.C.rootSystem.root = symplecticCoordinateRoots b)
    (i₀ : ι) (Λ : Q.C.DominantRealParameter) (hχ : X.HasInfinitesimalCharacter Λ.centralCharacter)
    (hout : Λ.OutsideFPP) :
    (∀ i, (b.repr (ψ) i).im = 0) ∧
      ∃ ℓ h, AbsoluteSpectralGap (Set.range fun i ↦ |selectedCoordinates I h23 b i|) ℓ h := by
  let _ : Nontrivial V := I.irreducible.1
  obtain ⟨z, hz⟩ := exists_ne (0 : V)
  have hc : Q.C.centralCharacter (ψ) = Q.C.centralCharacter Λ.val.val := by
    ext a
    exact smul_left_injective ℂ hz (((I.selectedLevi h23).character_shift a z).symm.trans (hχ a z))
  obtain ⟨hreal, ℓ, h, gap⟩ := native_absolute_gap Q.C b hr i₀ Λ hout
  obtain ⟨w, hw⟩ := (Q.C.centralCharacter_eq_iff _ _).mp hc
  obtain ⟨hψ, he⟩ := coordinateSquares_real_and_absolute b (ψ) Λ.val.val
    ((congrArg (symplecticCoordinateSquares b) hw).trans
      (symplecticCoordinateSquares_weyl Q.C.rootSystem b hr w Λ.val.val)) hreal
  have hrange : Set.range (fun i ↦ |(b.repr (ψ) i).re|) =
      Set.range (fun i ↦ |(b.repr Λ.val.val i).re|) := by
    ext y
    simpa only [coordinateAbsoluteRealSpectrum, Multiset.mem_map, Finset.mem_val,
      Finset.mem_univ, true_and, Set.mem_range] using
      (show y ∈ coordinateAbsoluteRealSpectrum b (ψ) ↔
        y ∈ coordinateAbsoluteRealSpectrum b Λ.val.val by rw [he])
  exact ⟨hψ, ℓ, h, hrange.symm ▸ gap⟩

end ClassicalFPP.SectionFive
