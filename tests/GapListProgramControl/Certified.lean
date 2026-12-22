import GapListProgramControl.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapListProgramControl.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapListProgramControl "article.tex" using GapListProgramControl.Proofs
