import GapUnblockJB140.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB140.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB140 "article.tex" using GapUnblockJB140.Proofs
