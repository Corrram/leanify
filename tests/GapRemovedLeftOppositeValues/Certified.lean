import GapRemovedLeftOppositeValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRemovedLeftOppositeValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRemovedLeftOppositeValues "article.tex" using GapRemovedLeftOppositeValues.Proofs
