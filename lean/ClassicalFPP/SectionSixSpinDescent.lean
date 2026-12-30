import ClassicalFPP.SectionSixKernelDescent
import AlgebraicFPP.HCInflation

/-! Descent of nongenuine Harish--Chandra modules on the original vector space. -/

noncomputable section
set_option quotPrecheck false
open ClassicalFPP.RationalComodule TauCeti.Comodule
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g} {V : Type} [AddCommGroup V] [Module ℂ V]

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A
local notation "D" => ℂ ⊗[ℝ] B

variable (φ : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B)) (hφ : Function.Injective φ)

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

open ABPTV

private theorem equal_of_underlying {K l : Type} [Group K] [LieRing l] [LieAlgebra ℂ l]
    {J : HarishChandraPair K l} {X Y : HC.{0} J} (e : X.obj.obj = Y.obj.obj) :
    X = Y := by
  rcases X with ⟨⟨X,hX⟩,HX⟩
  rcases Y with ⟨⟨Y,hY⟩,HY⟩
  change X = Y at e
  subst Y
  rfl

variable (p : ABPTV.Inflation A B) (R : P.pairCoordinates.Presentation)
  (S : (p.upstairs P).pairCoordinates.Presentation)
  (X : HC.{0} S.pair)

local notation "M" => inCoordinates (P := (p.upstairs P).pairCoordinates) S X

/-- If the compact kernel acts trivially, the coefficient map descends.
Compatibility with the Lie algebra, finite generation and admissibility
hold on the same vector space. -/
private theorem descended_coefficients (d : RationalRepresentation A X.obj.V)
    (hd : corestrictRationalComodule p.pullℂ.toCoalgHom d = (M).coaction) :
    GKCoordinates.HarishChandra (R := R) P.pairCoordinates d X.obj.lieAction := by
  letI := S
  have hx : GKCoordinates.HarishChandra (R := S) (p.upstairs P).pairCoordinates
      (corestrictRationalComodule p.pullℂ.toCoalgHom d) X.obj.lieAction := by
    rw [hd]
    unfold GKCoordinates.HarishChandra
    rw [Representations.action_coaction]
    exact inCoordinates_hc (P := (p.upstairs P).pairCoordinates) S X
  obtain ⟨heq, hc, hfg⟩ := (GKCoordinates.harishChandra_iff _ _ _).mp hx
  obtain ⟨hl, ha⟩ := (GKCoordinates.compatible_iff _ _ _).mp heq
  letI := R
  let _ := d
  let _ := corestrictRationalComodule p.pullℂ.toCoalgHom d
  let _ := P.adjoint
  let _ := corestrictRationalComodule p.pullℂ.toCoalgHom P.adjoint
  refine (GKCoordinates.harishChandra_iff _ _ _).mpr
    ⟨(GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩, ?_, hfg⟩
  · intro T
    obtain ⟨U, rfl⟩ := p.tangent.surjective T
    apply LinearMap.ext
    intro v
    have h := corestrict_coactComponent p.pullℂ.toCoalgHom d (tangentFunctional D U) v
    rw [p.differential U] at h
    exact (LinearMap.congr_fun (hl U) v).trans h
  · let _ := tensor ℂ D 𝔤 X.obj.V
    obtain ⟨F, hF⟩ := ha
    let t := tensor ℂ C 𝔤 X.obj.V
    let _ := t
    refine ⟨⟨F.toLinearMap, ?_⟩, hF⟩
    apply (corestrict_colinear_iff p.pullℂ.toCoalgHom p.injectiveℂ t d F.toLinearMap).mp
    rw [corestrict_tensor_eq p.pullℂ P.adjoint d]
    exact F.map_coact
  · exact finiteMultiplicities_down p.pullℂ p.injectiveℂ d hc

/-- A nongenuine Harish–Chandra module is the inflation of a module
for the quotient. The equality holds on the original vector space. -/
theorem nongenuine_descends
    (hq : QuotientCoordinates p.pullℂ)
    (hk : ∀ k : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ),
      WithConv.toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 →
      ∀ v, atPoint k.ofConv (M).coaction v = v) :
    ∃ Y : HC.{0} R.pair, p.inflate R S Y = X := by
  obtain ⟨d, hd⟩ := descends_of_kernel p.pullℂ p.injectiveℂ hq (M).coaction hk
  have h := descended_coefficients p R S X d hd
  letI := R
  let Z := Representations.ofCoefficients (P := P.pairCoordinates) X.obj.V X.obj.lieAction d
    ((GKCoordinates.harishChandra_iff _ _ _).mp h).1
  let Y : HC.{0} R.pair := ⟨Z,Z.isHC_iff.mpr h⟩
  have hY : (inCoordinates R Y).coaction = d :=
    R.action_injective (inCoordinates_compact (P := P.pairCoordinates) R Y)
  refine ⟨Y,equal_of_underlying ?_⟩
  change Rep.of (joint (S.action (corestrictRationalComodule p.pullℂ.toCoalgHom
    (inCoordinates R Y).coaction)) X.obj.lieAction) = X.obj.obj
  rw [hY, hd, inCoordinates_compact, X.obj.joint_eq]
  rfl

end ClassicalFPP.SectionSix
