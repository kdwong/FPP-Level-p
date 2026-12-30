import AlgebraicFPP.Symplectic.AxesLie
import AlgebraicFPP.Symplectic.SignedSymplecticDiagonal
import AlgebraicFPP.Symplectic.QuaternionicPartition
import ClassicalFPP.ParabolicLeviReductive
import ClassicalFPP.SectionFiveQuaternionicContentParabolicStructure

/-! Decomposing the centralizer of a diagonal grading in the original Lie algebra. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t u v : ℕ}
local notation "I[" a "," b "]" => (Fin a ⊕ Fin b)
local notation "D[" a "," b "]" => (I[a,b] ⊕ I[a,b])
local notation "M[" a "," b "," R "]" => Matrix (D[a,b]) (D[a,b]) R
local notation "ε[" a "," b "]" => signaturePlaneSign (Fin a) (Fin b)
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "g[" a "," b "]" => quaternionicSymplecticRealLie (ε[a,b])
local notation "G[" a "," b "]" => ℂ ⊗[ℝ] (g[a,b])
local notation "P[" a "," b "]" => originalQuaternionicSymplecticCartanPair a b
local notation "E[" a "," b "]" => quaternionicSymplecticComplexification (ε[a,b])
  (signaturePlaneSign_square _ _)
local notation "H[" a "," b "]" => quaternionicDiagonalGrading (ε[a,b])
  (signaturePlaneSign_square _ _)

namespace AxisPartition
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
  {w : Fin p ⊕ Fin q → ℝ} {z : Fin u ⊕ Fin v → ℝ} (d : AxisPartition e w z)
variable {B C : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  {V : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair u v) C}

theorem grading_matrix : (E[p,q] (H[p,q] w)).val = grade w := by
  rw [quaternionicDiagonalGrading_matrix]
  exact symplecticLevi_diagonal_matrix (fun i ↦ (w i : ℂ))

theorem mem_levi (hQ : Q.grading.val = H[p,q] w) (x : G[p,q]) :
    x ∈ Q.l ↔ grade w * (E[p,q] x).val = (E[p,q] x).val * grade w := by
  rw [Q.mem_levi_iff_grading_lie_eq_zero,hQ,← (E[p,q]).injective.eq_iff,
    LieHom.map_lie,map_zero,Subtype.ext_iff]
  change ⁅(E[p,q] (H[p,q] w)).val,(E[p,q] x).val⁆ = 0 ↔ _
  rw [grading_matrix,Ring.lie_def,sub_eq_zero]

def join : (G[r,t] × G[u,v]) →ₗ⁅ℂ⁆ (G[p,q]) :=
  (E[p,q]).symm.toLieHom.comp ((assemble d.equiv).comp
    ((E[r,t]).toLieHom.prodMap (E[u,v]).toLieHom))

theorem join_blocks (x : G[r,t]) (y : G[u,v]) :
    blocks d.equiv ℂ (E[p,q] (d.join (x,y))).val =
      fromBlocks (E[r,t] x).val 0 0 (E[u,v] y).val := by
  change blocks d.equiv ℂ
    (E[p,q] ((E[p,q]).symm (assemble d.equiv (E[r,t] x,E[u,v] y)))).val = _
  rw [LieEquiv.apply_symm_apply,assemble_blocks]

theorem join_injective : Function.Injective d.join := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  have ht := (d.join_blocks x y).symm.trans
    ((congrArg (fun z ↦ blocks d.equiv ℂ (E[p,q] z).val) h).trans (d.join_blocks a b))
  exact Prod.ext ((E[r,t]).injective (Subtype.ext (congrArg Matrix.toBlocks₁₁ ht)))
    ((E[u,v]).injective (Subtype.ext (congrArg Matrix.toBlocks₂₂ ht)))

variable (hQ : Q.grading.val = quaternionicDiagonalGrading
    (signaturePlaneSign (Fin p) (Fin q)) (signaturePlaneSign_square _ _) w)
  (hV : V.grading.val = quaternionicDiagonalGrading
    (signaturePlaneSign (Fin u) (Fin v)) (signaturePlaneSign_square _ _) z)

include hQ hV in
theorem join_mem (x : G[r,t]) (y : V.l) : d.join (x,y.val) ∈ Q.l :=
  (mem_levi hQ _).mpr (d.grading.join (d.join_blocks x y.val) ((mem_levi hV _).mp y.property))

include d hQ hV in
theorem joint_range (x : Q.l) :
    ∃ (y : G[r,t]) (a : V.l), d.join (y,a.val) = x.val := by
  obtain ⟨Y,Z,he,hz⟩ := (d.grading.centralizer _).mp ((mem_levi hQ _).mp x.property)
  obtain ⟨y,a,hj,_,ha⟩ := from_blocks d.equiv (x := E[p,q] x.val) he
  have hm : (E[u,v]).symm a ∈ V.l := by
    rw [mem_levi hV,LieEquiv.apply_symm_apply,ha]
    exact hz
  refine ⟨(E[r,t]).symm y,⟨(E[u,v]).symm a,hm⟩,?_⟩
  change (E[p,q]).symm (assemble d.equiv
    (E[r,t] ((E[r,t]).symm y),E[u,v] ((E[u,v]).symm a))) = _
  rw [LieEquiv.apply_symm_apply,LieEquiv.apply_symm_apply,hj,LieEquiv.symm_apply_apply]

def leviMap : (G[r,t] × V.l) →ₗ⁅ℂ⁆ Q.l where
  toFun x := ⟨d.join (x.1,x.2.val),d.join_mem hQ hV x.1 x.2⟩
  map_add' x y := Subtype.ext (map_add d.join (x.1,x.2.val) (y.1,y.2.val))
  map_smul' c x := Subtype.ext (map_smul d.join c (x.1,x.2.val))
  map_lie' {x y} := Subtype.ext (LieHom.map_lie d.join (x.1,x.2.val) (y.1,y.2.val))

def levi : (G[r,t] × V.l) ≃ₗ⁅ℂ⁆ Q.l :=
  LieEquiv.ofBijective (d.leviMap hQ hV) (by
    constructor
    · intro x y h
      have he : (x.1,x.2.val) = (y.1,y.2.val) := d.join_injective (congrArg Subtype.val h)
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      exact Prod.ext h₁ (Subtype.ext h₂)
    · intro x
      obtain ⟨y,a,he⟩ := d.joint_range hQ hV x
      exact ⟨(y,a),Subtype.ext he⟩)

theorem levi_blocks (x : G[r,t]) (y : V.l) :
    blocks d.equiv ℂ (E[p,q] (d.levi hQ hV (x,y)).val).val =
      fromBlocks (E[r,t] x).val 0 0 (E[u,v] y.val).val :=
  d.join_blocks x y.val

end AxisPartition
end ClassicalFPP.SectionFive
