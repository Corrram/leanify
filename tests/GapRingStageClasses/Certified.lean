import GapRingStageClasses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRingStageClasses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRingStageClasses "article.tex" using GapRingStageClasses.Proofs
