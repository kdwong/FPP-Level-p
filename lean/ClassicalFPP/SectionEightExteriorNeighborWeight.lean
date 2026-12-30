import ClassicalFPP.SectionEightExteriorNeighborMap
import ClassicalFPP.SectionEightFullDeterminantCharacter
import ClassicalFPP.SectionEightResidualPieri

/-! The sign of the exterior square is determined by the two permitted changes in the full row. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Alt" => alternating (Fin n)
local notation "H₀" => ((C.scalarElement : P.k) : 𝔤)

open ABPTV RationalComodule
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  {μ τ : CompactType A} (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ)
  (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hb : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    b (atPoint p μ.action v) = p (η : ℂ ⊗[ℝ] A) * b v)
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "I" => Index r δ
open ABPTV RationalComodule
variable {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {t j : ℤ} (L : Retains (Sites.ofWeight m hm hp) n t)
  (hη : ∀ D, C.determinantTrace ((t:ℂ)/2) (P.inclusion D) =
    tangentFunctional (ℂ ⊗[ℝ] A) D (η : ℂ ⊗[ℝ] A))
local notation "S" => Sites.ofWeight m hm hp

include L in
theorem full_edge_weight (hn : 2 ≤ n) (hj : Permitted (S) n t j) :
    C.weight (newRow (S) m n t j) C.scalarElement - C.weight m C.scalarElement = (j:ℂ)*2 := by
  obtain ⟨i,k,hik,he⟩ := edge_iff_pair L hn hj.sign
  have eq : newRow (S) m n t j = exteriorShift m (L.index i) (L.index k) j := by
    funext u
    simp only [newRow,increment,exteriorShift,he]
  rw [eq,← LinearMap.sub_apply,C.weight_change m (L.injective.ne hik),
    LinearMap.smul_apply,LinearMap.add_apply,C.basis_apply,C.basis_apply,
    C.scalarElement_coord,C.scalarElement_coord,smul_eq_mul,one_add_one_eq_two]

include hA hK hb hη L in
theorem full_exterior_equiv (hn : 2 ≤ n) (hj : Permitted (S) n t j)
    (hτ : D.IsHighestWeight τ (C.weight (newRow (S) m n t j))) (hN : D.IsNeighbor μ τ) :
    ∃ e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] alternating I,
      ∀ (p : (A₁) →ₐ[ℂ] ℂ) v, C.exteriorDirection hd (j:ℝ) (e (atPoint p τ.action v)) =
        p (η:A₁) • atPoint p P.adjoint (C.exteriorDirection hd (j:ℝ) (e v)) := by
  have hs : (j:ℝ) = 1 ∨ (j:ℝ) = -1 := by rcases hj.sign with rfl|rfl <;> simp
  apply C.exterior_neighbor_map hd hA hK b η hb (j:ℝ) hs hN hτ
  rw [← hη,P.compactTangentEquiv_inclusion,C.determinant_diagonal,← L.weight_trace C]
  simpa only [Complex.ofReal_intCast] using C.full_edge_weight L hn hj

end ClassicalFPP.SectionEight.StarCoordinates
