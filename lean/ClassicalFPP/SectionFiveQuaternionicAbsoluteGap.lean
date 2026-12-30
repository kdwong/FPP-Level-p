import AlgebraicFPP.Symplectic.SelectedParameter
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.BottomLayerApplications
import ClassicalFPP.SectionFourNativeGap

/-! The type C gap on the chosen full Cartan and its selected Levi parameter. -/

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Module LieAlgebra ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFive

variable {A B g ι : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing B] [HopfAlgebra ℂ B] [Fintype ι] [DecidableEq ι]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q} {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
  (h23 : ABPTV.Theorem23Statement P) (b : Basis ι ℂ (Module.Dual ℂ Q.C.h))

local notation "ψ" => (C.selectedAtFineParameter I h23).parameter + Q.rhoU

def selectedCoordinates (i : ι) : ℝ := (b.repr (ψ) i).re

/-- The complex coordinates of a dominant real parameter of type C
are real, by evaluation on the long coroots. -/
private theorem typeC_real_coordinates
    (hr : Set.range Q.C.rootSystem.root = symplecticCoordinateRoots b)
    (Λ : Q.C.DominantRealParameter) : ∀ i, (b.repr Λ.val.val i).im = 0 := by
  let R := Q.C.rootSystem
  have pair (α : Q.C.h.root) : R.coroot' α Λ.val.val = (Λ.pairCoroot α : ℂ) := by
    let _ := RootPairing.IsValuedIn.trans Q.C.rootSystem ℝ ℤ
    exact (Q.C.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ Λ.val
      (Q.C.realRootSystem.coroot α)).symm
  intro i
  obtain ⟨α, hα⟩ : ∃ α, R.root α = 2 • b i := by
    change 2 • b i ∈ Set.range Q.C.rootSystem.root
    rw [hr]
    exact ⟨Sum.inl i, Sum.inr i, by simp, by simp [signedCoordinateVector, two_smul]⟩
  have h := pair α
  rw [complex_symplectic_long_corootFunctional R b hr α i hα] at h
  exact congrArg Complex.im h

/-- The fine parameter attached to a real infinitesimal character
has the same absolute spectrum, with no condition on the gaps. -/
theorem selected_absolute_character (hr : Set.range Q.C.rootSystem.root = symplecticCoordinateRoots b)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    (∀ i, (b.repr (ψ) i).im = 0) ∧
      coordinateAbsoluteRealSpectrum b (ψ) = coordinateAbsoluteRealSpectrum b Λ.val.val := by
  let _ : Nontrivial X.obj.V := I.irreducible.1
  obtain ⟨z, hz⟩ := exists_ne (0 : X.obj.V)
  have hc : Q.C.centralCharacter (ψ) = Q.C.centralCharacter Λ.val.val := by
    ext a
    exact smul_left_injective ℂ hz (((C.selectedAtFineParameter I h23).character_shift a z).symm.trans (hχ a z))
  obtain ⟨w, hw⟩ := (Q.C.centralCharacter_eq_iff _ _).mp hc
  exact coordinateSquares_real_and_absolute b (ψ) Λ.val.val
    ((congrArg (symplecticCoordinateSquares b) hw).trans
      (symplecticCoordinateSquares_weyl Q.C.rootSystem b hr w Λ.val.val)) (typeC_real_coordinates b hr Λ)

/-- A simple root violating the unit bound separates the absolute values
of the shifted parameter of the selected Levi, in the specified basis. -/
theorem selected_absolute_gap (hr : Set.range Q.C.rootSystem.root = symplecticCoordinateRoots b)
    (i₀ : ι) (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hout : Λ.OutsideFPP) :
    (∀ i, (b.repr (ψ) i).im = 0) ∧
      ∃ ℓ h, AbsoluteSpectralGap (Set.range fun i ↦ |selectedCoordinates I h23 b i|) ℓ h := by
  obtain ⟨_, ℓ, h, gap⟩ := native_absolute_gap Q.C b hr i₀ Λ hout
  obtain ⟨hψ,he⟩ := selected_absolute_character I h23 b hr Λ hχ
  have hrange : Set.range (fun i ↦ |(b.repr (ψ) i).re|) =
      Set.range (fun i ↦ |(b.repr Λ.val.val i).re|) := by
    ext y
    simpa only [coordinateAbsoluteRealSpectrum, Multiset.mem_map, Finset.mem_val,
      Finset.mem_univ, true_and, Set.mem_range] using
      (show y ∈ coordinateAbsoluteRealSpectrum b (ψ) ↔
        y ∈ coordinateAbsoluteRealSpectrum b Λ.val.val by rw [he])
  exact ⟨hψ, ℓ, h, hrange.symm ▸ gap⟩

end ClassicalFPP.SectionFive
