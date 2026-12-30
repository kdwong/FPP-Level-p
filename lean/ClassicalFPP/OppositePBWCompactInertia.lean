import ClassicalFPP.OppositePBWCompactHermitian
import ClassicalFPP.RationalIsotypicPolynomialInertia

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v k
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hreal : P.AdjointDefinedOverReal) (Z : Representations.{v} Q.leviPair)

local notation "W" => UniversalEnvelopingAlgebra ℂ Q.u ⊗[ℂ] Z.V
local notation "J" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "γ" => Q.leviPairConjugation hreal

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hB : AlgebraicPointsSeparate B) (hconn : ∀ a : B, a * a = a → a = 0 ∨ a = 1)
  {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
  (hc : ∀ a : B, Continuous fun k ↦ (ε k).ofConv a)
  (hrealK : ∀ x : K, (Q.leviPairConjugation hreal).coordinate.point (ε x) = ε x)

include hB hconn hε hc hrealK in
/-- On the weakly good ray the positive and negative indices of the
opposite-induced Hermitian family are constant on every full compact
Levi isotypic space of the fixed rational representation. -/
theorem exists_oppositePBW_constantCompactLeviInertia
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (b : Z.InvariantHermitianForm γ) (hb : b.toForm.Nondegenerate)
    (hfinite : ∀ (T : Type (max g v)) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (cT : TauCeti.Comodule ℂ B T), letI := cT; letI := (J).coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B T (J).V)) :
    ∃ (c : TauCeti.Comodule ℂ B (W))
      (H : ℝ → (W) →ₗ⋆[ℂ] (W) →ₗ[ℂ] ℂ),
      ∀ (T : Type (max g v)) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
        (cT : TauCeti.Comodule ℂ B T),
        letI := cT
        letI := c
        (Nontrivial T ∧ ∀ S : TauCeti.Subcomodule ℂ B T, S = ⊥ ∨ S = ⊤) →
        let M := LinearMap.range (evaluation (A := B) («U» := T) (V := (W)))
        letI : Module ℝ M := Module.restrictScalars ℝ ℂ M
        let Qr (r : ℝ) := (hermitianRealPart ((H r).domRestrict₁₂ M M)).toQuadraticMap
        ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t →
          sigPos (Qr s) = sigPos (Qr t) ∧ sigNeg (Qr s) = sigNeg (Qr t) := by
  obtain ⟨c, _, H, _, ⟨e, he⟩, _, hs, hnd, _, _, hinv, hpoly⟩ :=
    Q.exists_oppositePBW_compactInvariantHermitianFamily hreal Z hB hconn lam hgood hχ b hb
  refine ⟨c, H, ?_⟩
  intro T _ _ _ cT
  let _ := c
  let _ := cT
  let _ := (J).coaction
  intro hT
  let : AddCommGroup (TauCeti.Comodule.Hom ℂ B T (W)) := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup (TauCeti.Comodule.Hom ℂ B T (J).V) := Module.addCommMonoidToAddCommGroup ℂ
  let j : TauCeti.Comodule.Hom ℂ B (W) (J).V := ⟨e.toLinearMap, he⟩
  let F : TauCeti.Comodule.Hom ℂ B T (W) →ₗ[ℂ] TauCeti.Comodule.Hom ℂ B T (J).V :=
    { toFun := fun f ↦ j.comp f
      map_add' := fun f g ↦ by ext u; exact j.toLinearMap.map_add (f u) (g u)
      map_smul' := fun a f ↦ by ext u; exact j.toLinearMap.map_smul a (f u) }
  let : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B T (J).V) := hfinite T cT
  let : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B T (W)) :=
    Module.Finite.of_injective F (fun f g h ↦ by
      ext u
      exact e.injective (congrArg (fun q : TauCeti.Comodule.Hom ℂ B T (J).V ↦ q u) h))
  dsimp only
  intro s t hs₀ ht₀
  let : PreconnectedSpace (Set.Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
  have hK (r : Set.Ici (0 : ℝ)) (k : K) (x y : W) :
      H r (atPoint (ε k).ofConv c x) (atPoint (ε k).ofConv c y) = H r x y := by
    simpa only [hrealK] using hinv r (ε k) x y
  exact rationalIsotypic_inertia_eq_of_realPolynomial ε hε hc hT
    Subtype.val continuous_subtype_val (fun r : Set.Ici (0 : ℝ) ↦ H r)
    (fun r ↦ hs r) (fun r ↦ hnd r r.property) hK
    (fun x y ↦ let ⟨p, hp⟩ := hpoly x y; ⟨p, fun r ↦ hp r⟩) ⟨s, hs₀⟩ ⟨t, ht₀⟩

end ClassicalFPP.ProperThetaStableParabolic
