import AlgebraicFPP.UnitaryBalancedGaps
import AlgebraicFPP.UnitarySingleEmbedding

/-! The actual one-block representation and its prescribed angular line. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k

variable {X : Representations.{0} P} {s : ℂ}

/-- In the one-block case the normalized calculation takes place
on the specified simple subquotient itself. -/
theorem single_block_negative (hd : d.IsValid) (h : d.length = 1)
    (hb : (d.block k).topSize = (d.block k).bottomSize)
    (hx : d.ParallelogramExponents k) (hs : s*s = 1)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (ho : ((d.block k).orientationOffset : ℂ) * s = 1/2 - (a : ℂ))
    (hX : Q.Selects X) {v : X.V}
    (hv : X.CompactEigen (fun x ↦ d.angularTrace 0 (C.lie x)) v)
    (H : X.InvariantHermitianForm F.conjugation) (hp : 0 < (H.toForm v v).re) :
    ∃ t, Q.NeighborFamily k (fun _ ↦ false) s (X.action.comp Q.levi.incl) t ∧
      ∃ i j, (H.toForm (t i j) (t i j)).re < 0 := by
  obtain ⟨i,hi⟩ := boundary_exponent k hd hb hx
  obtain ⟨Z,Y,U,f,g',hZ,hY,hf,hg,hfi,hgs⟩ := hX
  let π : U ⟶ X := ofMap g' hg
  obtain ⟨u,hu,hu'⟩ := hv.lift R.linearReductivity π hgs
  have hv' : Q.AngularVector (fun _ ↦ false) (U.action.comp Q.levi.incl) u := by
    rintro _ ⟨T,rfl⟩
    obtain ⟨j,_,e⟩ := Q.ambient_restriction.1
    refine hu' (Q.levi.incl (Q.leviPair.inclusion T)) ⟨j T,?_⟩
    have he : P.inclusion.comp j = Q.levi.incl.comp Q.leviPair.inclusion :=
      e.trans Q.levi_inclusion.1.symm
    exact DFunLike.congr_fun he T
  have hp' : 0 < ((H.pullback π).toForm u u).re := by
    change 0 < (H.toForm (linearMap π u) (linearMap π u)).re
    rw [hu]
    exact hp
  obtain ⟨j,hj,ej⟩ := Q.single_embedding h hY
  have em (x : Q.levi) (w : U.V) :
      (j.comp f) (U.action (Q.levi.incl x) w) = Z.action x (j.comp f w) := by
    have e : f (U.action x.val w) = Y.action x.val (f w) := hf.1 x.val w
    exact (congrArg j e).trans (ej x (f w))
  obtain ⟨t,ht,l,m,hn⟩ := Q.invariant_balanced_negative k hd hb hi hs ha ha'
    (b := fun _ ↦ false) ho hZ Q.levi.incl (j.comp f) (hj.comp hfi) em hv'
    (fun _ _ e ↦ e) (H.pullback π) hp'
  have ht' := Q.map_neighbor k (σ := X.action.comp Q.levi.incl) ht g'
    (fun x w ↦ hg.1 x.val w)
  exact ⟨_,ht',l,m,hn⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
