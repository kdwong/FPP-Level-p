import ClassicalFPP.SectionFourOriginalAmbientParameterSpectrum
import ClassicalFPP.SectionFourCentralDualPair
import ClassicalFPP.SectionFourNativeChamberCharacter
import ClassicalFPP.SectionFourCentralCommonRootCoordinates

/-! The normalized infinitesimal parameter of the dual algebraic
module in the prescribed native chamber. -/

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open LieModule LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem transport_infinitesimalCharacter
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    (P : GKCoordinates A g) [P.Presentation] (φ : A →ₐc[ℂ] A) (j : g ≃ₗ⁅ℂ⁆ g)
    (hi : ∀ D : AlgebraicGroupLieAlgebra ℂ A,
      j (P.inclusion D) = P.inclusion (coordinateTangentMap φ D))
    (ha : ∀ (k : A →ₐ[ℂ] ℂ) (z : g),
      j (atPoint k P.adjoint z) = atPoint (k.comp φ.toAlgHom) P.adjoint (j z))
    (hA : AlgebraicPointsSeparate A) (Y : Representations.{0} P)
    {χ χ' : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}
    (hy : HasInfinitesimalCharacter Y.action χ)
    (he : χ' = χ.comp (envelopingCenterMapOfLieEquiv j)) :
    HasInfinitesimalCharacter
      ((pairCoordinateTransportFunctor P P φ j.toLieHom hi ha hA).obj Y).action χ' := by
  change HasInfinitesimalCharacter (Y.action.comp j.toLieHom) χ'
  rw [he]
  exact HasInfinitesimalCharacter.comp_lieEquiv j hy

variable (r : ℕ)

local notation "g₀" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "P₀" => originalSymplecticCartanPair r
local notation "P" => (P₀).pairCoordinates
local notation "𝔱" => originalNativeFullCartan r
local notation "B" => originalNativeFullWeightBasis r
local notation "J" => centralDualLie r

private local instance : IsKilling ℝ g₀ := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

private theorem centralDual_nativeCartan_map : (𝔱).map (J).toLieHom = 𝔱 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := centralDualLie_fullCartan r ⟨y, hy⟩
    change J y = -y at h
    change J y ∈ 𝔱
    rw [h]
    exact (𝔱).neg_mem hy
  · intro hx
    refine ⟨-x, (𝔱).neg_mem hx, ?_⟩
    have h := centralDualLie_fullCartan r ⟨x, hx⟩
    change J x = -x at h
    change J (-x) = x
    rw [map_neg, h, neg_neg]

private def centralDualNativeCartan : 𝔱 ≃ₗ⁅ℂ⁆ 𝔱 :=
  (J).ofSubalgebras 𝔱 𝔱 (centralDual_nativeCartan_map r)

private theorem centralDualNativeCartan_neg (H : 𝔱) :
    centralDualNativeCartan r H = -H := Subtype.ext (centralDualLie_fullCartan r H)

private theorem character_on_reversed_cartan {L : Type}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (H : a)
    (hreg : ∀ α : a.root, (α.1 H).re ≠ 0)
    (hneg : ∀ α : a.root, (α.1 (-H)).re ≠ 0)
    (F : L ≃ₗ⁅ℂ⁆ L) (hm : a.map F.toLieHom = a)
    (he : ∀ x, F.ofSubalgebras a a hm x = -x) (lam : Module.Dual ℂ a) :
    ((PositiveCartan.mk a H hreg).centralCharacter lam).comp
      (envelopingCenterMapOfLieEquiv F) =
      (PositiveCartan.mk a (-H) hneg).centralCharacter (-lam) := by
  let e := F.ofSubalgebras a a hm
  let D := PositiveCartan.mk a (-H) hneg
  let D' := PositiveCartan.mk a H hreg
  have hH : e (-H) = H := (he (-H)).trans (neg_neg H)
  have hpos (X : positiveRootSubalgebra a (-H)) : F X.val ∈ positiveRootSubalgebra a H := by
    have hp := positiveRootSubalgebra_comap_of_complex_lieEquiv F a a hm (-H)
    change positiveRootSubalgebra a (-H) = (positiveRootSubalgebra a (e (-H))).comap F.toLieHom at hp
    rw [hH] at hp
    exact (congrArg (fun S : LieSubalgebra ℂ L ↦ X.val ∈ S) hp).mp X.property
  obtain ⟨E, hE, _⟩ := exists_rootEquiv_with_weights a a F hm
  refine PositiveCartan.centralCharacter_comp_centerMap_of_shiftedWeight D D' F e
    (fun _ ↦ rfl) hpos (-lam) lam ?_
  intro X
  exact congrArg₂ (fun u v : ℂ ↦ u + v)
    ((congrArg lam (he X)).trans (map_neg lam X))
    (PositiveCartan.rho_eval_transport D D' E e hH hE X)

private theorem nativeSquares_neg {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] (b : Module.Basis I ℂ V) (x : V) :
    symplecticCoordinateSquares b (-x) = symplecticCoordinateSquares b x := by
  unfold symplecticCoordinateSquares
  exact congrArg (fun f : I → ℂ ↦ (Finset.univ : Finset I).val.map f)
    (show (fun i ↦ (b.repr (-x) i) ^ 2) = (fun i ↦ (b.repr x i) ^ 2) by
      funext i
      simp)

private theorem centralDual_nativeParameter
    (H H' : 𝔱) (hH : ∀ α : (𝔱).root, (α.1 H).re ≠ 0)
    (hH' : ∀ α : (𝔱).root, (α.1 H').re ≠ 0)
    (x : Module.Dual ℂ 𝔱) :
    ∃ ψ : Module.Dual ℂ 𝔱,
      (PositiveCartan.mk 𝔱 H' hH').centralCharacter ψ =
        ((PositiveCartan.mk 𝔱 H hH).centralCharacter x).comp (envelopingCenterMapOfLieEquiv J) ∧
      symplecticCoordinateSquares (B) ψ = symplecticCoordinateSquares (B) x := by
  have hneg : ∀ α : (𝔱).root, (α.1 (-H)).re ≠ 0 := by
    intro α
    simpa only [map_neg, Complex.neg_re, neg_ne_zero] using hH α
  have hχ := character_on_reversed_cartan 𝔱 H hH hneg J (centralDual_nativeCartan_map r)
    (centralDualNativeCartan_neg r) x
  obtain ⟨ψ, hψ, hsq⟩ := nativeChambers_exists_parameter r (-H) H' hneg hH' (-x)
  exact ⟨ψ, hψ.trans hχ.symm, hsq.trans (nativeSquares_neg (B) x)⟩

set_option maxHeartbeats 600000 in
/-- Choose a real parameter for the dual module in any prescribed
native chamber, with exactly the same absolute spectrum as the
original module. -/
theorem centralDual_nativeSpectrum
    (Y : Representations.{0} P)
    (H H' : 𝔱) (hH : ∀ α : (𝔱).root, (α.1 H).re ≠ 0)
    (hH' : ∀ α : (𝔱).root, (α.1 H').re ≠ 0)
    (initialParameter : Module.Dual ℂ 𝔱)
    (hparam : HasInfinitesimalCharacter Y.action ((PositiveCartan.mk 𝔱 H hH).centralCharacter initialParameter))
    (hreal : ∀ i, ((B).repr initialParameter i).im = 0) :
    ∃ ψ : Module.Dual ℂ 𝔱,
      HasInfinitesimalCharacter ((centralDualFunctor r).obj Y).action
        ((PositiveCartan.mk 𝔱 H' hH').centralCharacter ψ) ∧
      (∀ i, ((B).repr ψ i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (B) ψ = coordinateAbsoluteRealSpectrum (B) initialParameter := by
  obtain ⟨ψ, hψ, hsq⟩ := centralDual_nativeParameter r H H' hH hH' initialParameter
  refine ⟨ψ, ?_, coordinateSquares_real_and_absolute (B) ψ initialParameter hsq hreal⟩
  exact transport_infinitesimalCharacter P (centralDualCompactCoordinate r).toBialgHom J
    (centralDualPair_inclusion r) (centralDualPair_adjoint r)
    (compactCoordinateAlgebraicPointsSeparate r) Y hparam hψ

end ClassicalFPP.SectionFour
