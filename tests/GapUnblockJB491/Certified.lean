import GapUnblockJB491.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB491.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB491 "article.tex" using GapUnblockJB491.Proofs
