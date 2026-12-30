import AlgebraicFPP.AngularOperatorReciprocity
import AlgebraicFPP.AngularFamily
import AlgebraicFPP.CartanSplitExchange
import AlgebraicFPP.CartanReciprocity

/-! The opposite parabolic for an arbitrary infinitesimal inducing action. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4600
set_option maxHeartbeats 845000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open Angular



attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "Fibre" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "q" => N.parabolicData.parabolic
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "S" => (N.parameterFunctor χ P.preservesBracket).obj Z
local notation "ev" => N.parameterEvaluation P.preservesBracket χ Z
local notation "j" => (θ).toLieHom.comp (q).incl

local notation "u" => N.parabolicData.compact.coordinate.toAlgHom

/-- Transport of a parabolic action graph through the Cartan involution
leaves the endomorphisms of the inducing space unchanged. -/
def cartanGraph (P : CartanPair A₀ g₀) {W : Type} [AddCommGroup W] [Module ℂ W]
    (G : Set ((ℂ ⊗[ℝ] g₀) × Module.End ℂ W)) : Set ((ℂ ⊗[ℝ] g₀) × Module.End ℂ W) :=
  (fun z ↦ (complexificationLieEquiv P.theta z.1,z.2)) '' G

theorem twistedFibre_iff_graph (hχ : (χ.value : B) = 1) (hB : AlgebraicPointsSeparate B)
    (X : Representations.{0} P.pairCoordinates) (e : X.V →ₗ[ℂ] Z.V) :
    Representations.IntertwinesRestriction (j) (r) X (Fibre) e ↔
      GraphEquations P.pairCoordinates (u) Z.coaction (cartanGraph P (N.operatorGraph χ Z)) X e := by
  have hco : (Fibre).coact = Z.coact :=
    congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact) (N.parameterFibre_coaction_eq χ Z hχ)
  unfold Representations.IntertwinesRestriction GraphEquations
  rw [compact_iff (u) Z.coaction hB X e, hco, and_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro h _ ⟨_,⟨Y,rfl⟩,rfl⟩ v
    exact h Y v
  · intro h Y v
    exact h _ ⟨_,⟨Y,rfl⟩,rfl⟩ v

theorem represents_twisted_graph (hχ : (χ.value : B) = 1) (hB : AlgebraicPointsSeparate B)
    (h : CartanEquivariant P) :
    Represents (GraphEquations P.pairCoordinates (u) Z.coaction
      (cartanGraph P (N.operatorGraph χ Z))) (twisted h (S)) (ev) := by
  have he := N.twistedFibre_iff_graph χ Z hχ hB
  exact ⟨(he _ _).mp (twisted_parameterEvaluation_intertwines h N χ Z),
    fun X e he' ↦ twisted_parameterEvaluation_existsUnique_lift h N χ Z X e
      ((he _ _).mpr he')⟩

variable {a : Type} [AddCommGroup a] [Module ℂ a] (D : SplitData N a)
  (h : CartanEquivariant P) (Y : g₀) (hy : P.theta Y = -Y)
  (hq : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))

local notation "G" μ:max => N.operatorGraph (D.character μ) Z
local notation "I" μ:max => ((N.parameterFunctor (D.character μ) P.preservesBracket).obj Z)

/-- Arbitrary finite sequences of adjacent comparisons are permitted.
The retained Levi factors need not act by scalars. -/
theorem generic_cartan_twist_of_graph (hB : AlgebraicPointsSeparate B)
    (hc : GenericChanges P.pairCoordinates (u) Z.coaction
      (fun μ ↦ G μ) (fun μ ↦ cartanGraph P (G (-μ)))) :
    Generic (fun μ ↦ Nonempty ((I μ) ≅ twisted h (I (-μ)))) := by
  apply Generic.mono hc
  intro μ hm
  exact hm.iso (N.represents_graph (D.character μ) Z P.preservesBracket (D.compact_trivial μ) hB)
    (N.represents_twisted_graph (D.character (-μ)) Z (D.compact_trivial _) hB h)

theorem regular_exchange_of_graph (hB : AlgebraicPointsSeparate B)
    (hc : GenericChanges P.pairCoordinates (u) Z.coaction
      (fun μ ↦ G μ) (fun μ ↦ cartanGraph P (G (-μ)))) :
    N.HasRegularExchange Z D h Y hy hq := by
  apply twoChamber_regular (N.splitOppositePair Z D h Y hy hq)
  apply (N.generic_cartan_twist_of_graph Z D h hB hc).mono
  intro μ hm
  obtain ⟨e⟩ := hm
  obtain ⟨f⟩ := N.splitOpposite_iso Z D h Y hy hq μ
  exact ⟨e ≪≫ f⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
