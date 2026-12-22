import GapLeftKanComponentCones.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftKanComponentCones.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftKanComponentCones "article.tex" using GapLeftKanComponentCones.Proofs
