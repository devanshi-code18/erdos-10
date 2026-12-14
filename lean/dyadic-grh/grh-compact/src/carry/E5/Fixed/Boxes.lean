import E5.Fixed.BuildX

/-!
# Proposition 8.10: the phase boxes (m = 10, t = tN/100) and their exact checks
-/

namespace E5

/-- λ = 1/2: 49 boxes, t = 65/100, target rate J = 2551/10000 -/
def boxes05 : List XParams := [mkBox (-4) (4) 65, mkBox (4) (12) 65, mkBox (-12) (-4) 65, mkBox (12) (20) 65, mkBox (-20) (-12) 65, mkBox (20) (28) 65, mkBox (-28) (-20) 65, mkBox (28) (37) 65, mkBox (-37) (-28) 65, mkBox (37) (46) 65, mkBox (-46) (-37) 65, mkBox (46) (56) 65, mkBox (-56) (-46) 65, mkBox (56) (68) 65, mkBox (-68) (-56) 65, mkBox (68) (81) 65, mkBox (-81) (-68) 65, mkBox (81) (96) 65, mkBox (-96) (-81) 65, mkBox (96) (114) 65, mkBox (-114) (-96) 65, mkBox (114) (136) 65, mkBox (-136) (-114) 65, mkBox (136) (162) 65, mkBox (-162) (-136) 65, mkBox (162) (194) 65, mkBox (-194) (-162) 65, mkBox (194) (233) 65, mkBox (-233) (-194) 65, mkBox (233) (281) 65, mkBox (-281) (-233) 65, mkBox (281) (338) 65, mkBox (-338) (-281) 65, mkBox (338) (404) 65, mkBox (-404) (-338) 65, mkBox (404) (479) 65, mkBox (-479) (-404) 65, mkBox (479) (563) 65, mkBox (-563) (-479) 65, mkBox (563) (654) 65, mkBox (-654) (-563) 65, mkBox (654) (748) 65, mkBox (-748) (-654) 65, mkBox (748) (843) 65, mkBox (-843) (-748) 65, mkBox (843) (937) 65, mkBox (-937) (-843) 65, mkBox (937) (1024) 65, mkBox (-1024) (-937) 65]

theorem boxes05_ok : allBoxOK boxes05 1 2 2551 10000 = true := by native_decide

/-- **Level set at λ = 1/2:** `|{α ∈ [0,1) : |U_L(α)| ≥ λL}| ≤ C·2^{−0.2551·L}` -/
theorem level_rate05 : ∃ C : ℝ, ∀ L : ℕ, MeasureTheory.volume (levelSet L ((1 : ℕ) / (2 : ℕ))) ≤
    ENNReal.ofReal (C * (2 : ℝ) ^ (-((2551 : ℕ) / (10000 : ℕ) : ℝ) * L)) :=
  level_of_boxes boxes05 1 2 2551 10000 (by norm_num) (by norm_num) boxes05_ok

/-- λ = 3/5: 39 boxes, t = 76/100, target rate J = 3565/10000 -/
def boxes06 : List XParams := [mkBox (-4) (4) 76, mkBox (4) (12) 76, mkBox (-12) (-4) 76, mkBox (12) (21) 76, mkBox (-21) (-12) 76, mkBox (21) (30) 76, mkBox (-30) (-21) 76, mkBox (30) (40) 76, mkBox (-40) (-30) 76, mkBox (40) (52) 76, mkBox (-52) (-40) 76, mkBox (52) (66) 76, mkBox (-66) (-52) 76, mkBox (66) (84) 76, mkBox (-84) (-66) 76, mkBox (84) (107) 76, mkBox (-107) (-84) 76, mkBox (107) (137) 76, mkBox (-137) (-107) 76, mkBox (137) (177) 76, mkBox (-177) (-137) 76, mkBox (177) (230) 76, mkBox (-230) (-177) 76, mkBox (230) (300) 76, mkBox (-300) (-230) 76, mkBox (300) (386) 76, mkBox (-386) (-300) 76, mkBox (386) (487) 76, mkBox (-487) (-386) 76, mkBox (487) (604) 76, mkBox (-604) (-487) 76, mkBox (604) (728) 76, mkBox (-728) (-604) 76, mkBox (728) (853) 76, mkBox (-853) (-728) 76, mkBox (853) (976) 76, mkBox (-976) (-853) 76, mkBox (976) (1024) 76, mkBox (-1024) (-976) 76]

theorem boxes06_ok : allBoxOK boxes06 3 5 3565 10000 = true := by native_decide

/-- **Level set at λ = 3/5:** `|{α ∈ [0,1) : |U_L(α)| ≥ λL}| ≤ C·2^{−0.3565·L}` -/
theorem level_rate06 : ∃ C : ℝ, ∀ L : ℕ, MeasureTheory.volume (levelSet L ((3 : ℕ) / (5 : ℕ))) ≤
    ENNReal.ofReal (C * (2 : ℝ) ^ (-((3565 : ℕ) / (10000 : ℕ) : ℝ) * L)) :=
  level_of_boxes boxes06 3 5 3565 10000 (by norm_num) (by norm_num) boxes06_ok

/-- λ = 7/10: 29 boxes, t = 88/100, target rate J = 4741/10000 -/
def boxes07 : List XParams := [mkBox (-5) (5) 88, mkBox (5) (15) 88, mkBox (-15) (-5) 88, mkBox (15) (26) 88, mkBox (-26) (-15) 88, mkBox (26) (38) 88, mkBox (-38) (-26) 88, mkBox (38) (54) 88, mkBox (-54) (-38) 88, mkBox (54) (75) 88, mkBox (-75) (-54) 88, mkBox (75) (105) 88, mkBox (-105) (-75) 88, mkBox (105) (151) 88, mkBox (-151) (-105) 88, mkBox (151) (219) 88, mkBox (-219) (-151) 88, mkBox (219) (317) 88, mkBox (-317) (-219) 88, mkBox (317) (441) 88, mkBox (-441) (-317) 88, mkBox (441) (590) 88, mkBox (-590) (-441) 88, mkBox (590) (751) 88, mkBox (-751) (-590) 88, mkBox (751) (910) 88, mkBox (-910) (-751) 88, mkBox (910) (1024) 88, mkBox (-1024) (-910) 88]

theorem boxes07_ok : allBoxOK boxes07 7 10 4741 10000 = true := by native_decide

/-- **Level set at λ = 7/10:** `|{α ∈ [0,1) : |U_L(α)| ≥ λL}| ≤ C·2^{−0.4741·L}` -/
theorem level_rate07 : ∃ C : ℝ, ∀ L : ℕ, MeasureTheory.volume (levelSet L ((7 : ℕ) / (10 : ℕ))) ≤
    ENNReal.ofReal (C * (2 : ℝ) ^ (-((4741 : ℕ) / (10000 : ℕ) : ℝ) * L)) :=
  level_of_boxes boxes07 7 10 4741 10000 (by norm_num) (by norm_num) boxes07_ok

/-- λ = 18/25: 29 boxes, t = 90/100, target rate J = 4997/10000 -/
def boxes072 : List XParams := [mkBox (-5) (5) 90, mkBox (5) (15) 90, mkBox (-15) (-5) 90, mkBox (15) (26) 90, mkBox (-26) (-15) 90, mkBox (26) (39) 90, mkBox (-39) (-26) 90, mkBox (39) (56) 90, mkBox (-56) (-39) 90, mkBox (56) (80) 90, mkBox (-80) (-56) 90, mkBox (80) (115) 90, mkBox (-115) (-80) 90, mkBox (115) (169) 90, mkBox (-169) (-115) 90, mkBox (169) (251) 90, mkBox (-251) (-169) 90, mkBox (251) (365) 90, mkBox (-365) (-251) 90, mkBox (365) (506) 90, mkBox (-506) (-365) 90, mkBox (506) (670) 90, mkBox (-670) (-506) 90, mkBox (670) (836) 90, mkBox (-836) (-670) 90, mkBox (836) (999) 90, mkBox (-999) (-836) 90, mkBox (999) (1024) 90, mkBox (-1024) (-999) 90]

theorem boxes072_ok : allBoxOK boxes072 18 25 4997 10000 = true := by native_decide

/-- **Level set at λ = 18/25:** `|{α ∈ [0,1) : |U_L(α)| ≥ λL}| ≤ C·2^{−0.4997·L}` -/
theorem level_rate072 : ∃ C : ℝ, ∀ L : ℕ, MeasureTheory.volume (levelSet L ((18 : ℕ) / (25 : ℕ))) ≤
    ENNReal.ofReal (C * (2 : ℝ) ^ (-((4997 : ℕ) / (10000 : ℕ) : ℝ) * L)) :=
  level_of_boxes boxes072 18 25 4997 10000 (by norm_num) (by norm_num) boxes072_ok

/-- λ = 4/5: 23 boxes, t = 100/100, target rate J = 6105/10000 -/
def boxes08 : List XParams := [mkBox (-6) (6) 100, mkBox (6) (18) 100, mkBox (-18) (-6) 100, mkBox (18) (32) 100, mkBox (-32) (-18) 100, mkBox (32) (51) 100, mkBox (-51) (-32) 100, mkBox (51) (80) 100, mkBox (-80) (-51) 100, mkBox (80) (129) 100, mkBox (-129) (-80) 100, mkBox (129) (213) 100, mkBox (-213) (-129) 100, mkBox (213) (344) 100, mkBox (-344) (-213) 100, mkBox (344) (513) 100, mkBox (-513) (-344) 100, mkBox (513) (710) 100, mkBox (-710) (-513) 100, mkBox (710) (905) 100, mkBox (-905) (-710) 100, mkBox (905) (1024) 100, mkBox (-1024) (-905) 100]

theorem boxes08_ok : allBoxOK boxes08 4 5 6105 10000 = true := by native_decide

/-- **Level set at λ = 4/5:** `|{α ∈ [0,1) : |U_L(α)| ≥ λL}| ≤ C·2^{−0.6105·L}` -/
theorem level_rate08 : ∃ C : ℝ, ∀ L : ℕ, MeasureTheory.volume (levelSet L ((4 : ℕ) / (5 : ℕ))) ≤
    ENNReal.ofReal (C * (2 : ℝ) ^ (-((6105 : ℕ) / (10000 : ℕ) : ℝ) * L)) :=
  level_of_boxes boxes08 4 5 6105 10000 (by norm_num) (by norm_num) boxes08_ok

/-- λ = 73/100: 27 boxes, t = 92/100, target rate J = 5125/10000 -/
def boxes073 : List XParams := [mkBox (-5) (5) 92, mkBox (5) (16) 92, mkBox (-16) (-5) 92, mkBox (16) (28) 92, mkBox (-28) (-16) 92, mkBox (28) (43) 92, mkBox (-43) (-28) 92, mkBox (43) (63) 92, mkBox (-63) (-43) 92, mkBox (63) (92) 92, mkBox (-92) (-63) 92, mkBox (92) (137) 92, mkBox (-137) (-92) 92, mkBox (137) (208) 92, mkBox (-208) (-137) 92, mkBox (208) (313) 92, mkBox (-313) (-208) 92, mkBox (313) (449) 92, mkBox (-449) (-313) 92, mkBox (449) (614) 92, mkBox (-614) (-449) 92, mkBox (614) (788) 92, mkBox (-788) (-614) 92, mkBox (788) (958) 92, mkBox (-958) (-788) 92, mkBox (958) (1024) 92, mkBox (-1024) (-958) 92]

theorem boxes073_ok : allBoxOK boxes073 73 100 5125 10000 = true := by native_decide

/-- **Level set at λ = 73/100:** `|{α ∈ [0,1) : |U_L(α)| ≥ λL}| ≤ C·2^{−0.5125·L}` -/
theorem level_rate073 : ∃ C : ℝ, ∀ L : ℕ, MeasureTheory.volume (levelSet L ((73 : ℕ) / (100 : ℕ))) ≤
    ENNReal.ofReal (C * (2 : ℝ) ^ (-((5125 : ℕ) / (10000 : ℕ) : ℝ) * L)) :=
  level_of_boxes boxes073 73 100 5125 10000 (by norm_num) (by norm_num) boxes073_ok

end E5
