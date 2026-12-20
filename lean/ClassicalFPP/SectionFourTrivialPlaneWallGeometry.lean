import ClassicalFPP.SectionFourTrivialPrescribedFineCoefficients
import ClassicalFPP.SectionFourTrivialPrescribedPlaneLineStages
import ClassicalFPP.SectionFourTrivialPrescribedWallBlocks

noncomputable section

set_option quotPrecheck false

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "grade" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ax" => Fin r ⊕ Fin r

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
variable
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin (n + 1) ⊕ Fin (n + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card)

local notation "a" => s.descendingFlag i.castSucc
local notation "y" => s.descendingWall i

variable (p : Fin R) (q : Fin b) (sgn : Bool)

local notation "f" => prescribedPlaneLineFrame e p q
local notation "ε" => prescribedPlaneLineSign e p sgn
local notation:max "axisPos" k:arg => exchangeSignedAxes ε (Sum.inl (f (Sum.inl k)))
local notation "Jp" => (Sum.inl p : J)
local notation "Jq" => (Sum.inr (Sum.inr q) : J)
local notation "hpq" => (Sum.inl_ne_inr : Jp ≠ Jq)
local notation "L" => ComplementaryRootSignature.exchangeBlockMap Jp Jq hpq
local notation "lab" => (L ∘ lemma47ProductBlockLabel (n := n) e)
local notation "act" => some (⟨Jp,hpq⟩ : {z : J // z ≠ Jq})

theorem prescribedPlaneLineAxis_active (j : Fin 3) :
    lab (prescribedPlaneLineAxes e p q j) = act := by
  induction j using Fin.lastCases with
  | last =>
    rw [show prescribedPlaneLineAxes e p q (Fin.last 2) = e (.inr ⟨Jq,0⟩) from
      prescribedPlaneLineFrame_line e p q]
    simpa [lemma47ProductBlockLabel] using
      (splitExchangeWallLabels_eq_active Jp Jq hpq Jq).2 (.inr rfl)
  | cast j =>
    rw [show prescribedPlaneLineAxes e p q j.castSucc = e (.inr ⟨Jp,j⟩) from
      prescribedPlaneLineFrame_plane e p q j]
    simpa [lemma47ProductBlockLabel] using
      (splitExchangeWallLabels_eq_active Jp Jq hpq Jp).2 (.inl rfl)

theorem prescribedPlaneLineAxis_active_iff (z : Fin r) :
    lab z = act ↔ z ∈ Set.range (prescribedPlaneLineAxes e p q) := by
  constructor
  · intro hz
    obtain ⟨z,rfl⟩ := e.surjective z
    rcases z with z | ⟨z,j⟩
    · simp [Function.comp_apply, lemma47ProductBlockLabel,
        ComplementaryRootSignature.exchangeBlockMap] at hz
    · have hz' : splitExchangeWallLabels Jp Jq hpq z = act := by
        simpa [Function.comp_apply, lemma47ProductBlockLabel,
          ComplementaryRootSignature.exchangeBlockMap] using hz
      have h := (splitExchangeWallLabels_eq_active Jp Jq hpq z).1 hz'
      rcases h with rfl | rfl
      · exact ⟨j.castSucc, prescribedPlaneLineFrame_plane e p q j⟩
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact ⟨2, prescribedPlaneLineFrame_line e p q⟩
  · rintro ⟨j,rfl⟩
    exact prescribedPlaneLineAxis_active e p q j

def prescribedPlaneLineActiveEquiv : Fin 3 ≃ {z : Fin r // lab z = act} :=
  Equiv.ofBijective (fun j ↦ ⟨f (.inl j),prescribedPlaneLineAxis_active e p q j⟩)
    ⟨fun _ _ h ↦ Sum.inl.inj ((f).injective (congrArg Subtype.val h)), fun z ↦ by
      obtain ⟨j,hj⟩ := (prescribedPlaneLineAxis_active_iff e p q z.val).1 z.property
      exact ⟨j,Subtype.ext hj⟩⟩

include hd he href in
theorem prescribedPlaneLineWall_label
    (hcross : ∀ u z : Ax, (grade a u < grade a z ∧ grade y u = grade y z) ↔
      (prescribedPlaneLineRoot p q sgn).Crosses (prescribedWallLabel e u) (prescribedWallLabel e z)) :
    ∀ u z : Fin r, |y u| = |y z| → lab u = lab z := by
  apply prescribedWall_abs_eq_blockMap e d S hd he s href i L _ hcross
  intro u z h
  have hsame : L (some Jp) = L (some Jq) :=
    ComplementaryRootSignature.exchangeBlockMap_same_active Jp Jq hpq
  cases sgn <;> rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact hsame | exact hsame.symm

include hd he href in
theorem prescribedPlaneLineWall_grade
    (hcross : ∀ u z : Ax, (grade a u < grade a z ∧ grade y u = grade y z) ↔
      (prescribedPlaneLineRoot p q sgn).Crosses (prescribedWallLabel e u) (prescribedWallLabel e z))
    (hc : ∀ u' v' : Fin 3, grade y (axisPos u') = grade y (axisPos v')) :
    let z (j : Fin r) := if ε j then -y j else y j
    let c := y (f (.inl 2))
    c ≠ 0 ∧ (∀ j : Fin 3, z (f (.inl j)) = c) ∧
      ∀ j : {j : Fin r // j ∉ Set.range (prescribedPlaneLineAxes e p q)},
        |z (f (.inr j))| ≠ |c| := by
  intro z c
  have hstage := prescribedComplementaryFlags_associated e d S s href (.some i.castSucc)
  let l := f (.inl 2)
  have hne' : grade a (.inr l) ≠ grade a (.inl l) := by
    intro h
    have hx := (hstage _ _).1 h
    have hxd : x l = d Jq := by simp [l,prescribedPlaneLineFrame_line,lemma47SplitAxis]
    change -x l = x l at hx
    linarith [hd Jq]
  have hc₀ : c ≠ 0 := by
    intro h
    have eq : grade y (.inr l) = grade y (.inl l) := by
      change -c = c
      rw [h,neg_zero]
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hn := (hcross (.inr l) (.inl l)).1 ⟨hlt,eq⟩
      cases sgn <;> simpa [l,prescribedPlaneLineRoot,prescribedPlaneLineFrame_line,
        prescribedWallLabel,ComplementaryRootSignature.Crosses] using hn
    · have hn := (hcross (.inl l) (.inr l)).1 ⟨hlt,eq.symm⟩
      cases sgn <;> simpa [l,prescribedPlaneLineRoot,prescribedPlaneLineFrame_line,
        prescribedWallLabel,ComplementaryRootSignature.Crosses] using hn
  refine ⟨hc₀,fun j ↦ ?_,fun j hj ↦ ?_⟩
  · have hGrade (j₀ : Fin 3) : grade y (axisPos j₀) = z (f (.inl j₀)) := by
      cases hsign : ε (f (.inl j₀)) <;>
        simp [z, exchangeSignedAxes, hsign, OrdinaryInduction.splitDiagonalWeights]
    have hLine : ε (f (.inl 2)) = false := prescribedPlaneLineSign_line e p q sgn
    have hzLine : z (f (.inl 2)) = c := by simp only [z, c, hLine, Bool.false_eq_true, if_false]
    exact (hGrade j).symm.trans ((hc j 2).trans ((hGrade 2).trans hzLine))
  · have habs (j : Fin r) : |z j| = |y j| := by cases h : ε j <;> simp [z,h]
    rw [habs] at hj
    have h := prescribedPlaneLineWall_label e d hd he S s href i p q sgn hcross _ _ hj
    exact j.property ((prescribedPlaneLineAxis_active_iff e p q j.val).1
      (h.trans (prescribedPlaneLineAxis_active e p q 2)))

end ClassicalFPP.SectionFour
