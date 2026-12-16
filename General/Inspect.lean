import Quartets
open Quartet
open scoped Classical
open Finset

/- Checks linking the seven-by-seven indexing of the article and the previous
   finite computation with the sum types of the general proof. -/
namespace Crosscheck

abbrev J := IX (R 2) (C 2)
def row : Fin 7 → J :=
  ![t 0 false,t 1 false,t 0 true,t 1 true,c 0,c 1,c 2]
def col : Fin 7 → J :=
  ![c 0,c 1,c 2,t 0 false,t 1 false,t 0 true,t 1 true]

theorem orderings : Function.Bijective row ∧ Function.Bijective col := by
  constructor
  · apply (Fintype.bijective_iff_injective_and_card row).mpr
    refine ⟨?_,by simp [J,R,C,IX]⟩
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · apply (Fintype.bijective_iff_injective_and_card col).mpr
    refine ⟨?_,by simp [J,R,C,IX]⟩
    intro i j
    fin_cases i <;> fin_cases j <;> decide

def words : Fin 7 → ℕ := ![15,23,47,87,127,127,127]
theorem maskSeven (r i : Fin 7) :
    Mask (row r) (col i) ↔ (words r).testBit i.val = true := by
  fin_cases r <;> fin_cases i <;> simp [Mask,row,col,words,t,c] <;> decide

theorem seven :
    (winning (G:=R 2) (D:=C 2) 2).card = 36 ∧
    IsLeast {n : ℕ | ∃ U : Family 2, Realizes U ∧ (successes U).card = n} 6 :=
  ⟨(general 2 (by decide)).2.2.2.2.2.2.1, (general 2 (by decide)).2.2.2.2.2.2.2.1⟩

theorem eleven :
    (winning (G:=R 3) (D:=C 3) 3).card = 1000 ∧
    IsLeast {n : ℕ | ∃ L : Finset (Rect 3), Covers L ∧ L.card = n} 3 :=
  ⟨(general 3 (by decide)).2.2.2.2.2.2.1,(general 3 (by decide)).2.2.2.2.2.1⟩

#print axioms orderings
#print axioms maskSeven
#print axioms seven
#print axioms eleven
end Crosscheck

#check Quartet.general
#print Quartet.Mask
#print Quartet.W
#print Quartet.Neg
#print Quartet.Hit
#print Quartet.Hits
#print Quartet.Covers
#print Quartet.Clean
#print Quartet.On
#check Quartet.realizes_iff
#check Quartet.open_dense
#check Quartet.improve
#check Quartet.isolate
#check Quartet.covers_iff
#check Quartet.maximin
#print Quartet.readings
#print Quartet.chooseGroup
#check Quartet.observation_bound
