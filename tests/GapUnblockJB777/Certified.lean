import GapUnblockJB777.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB777.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB777 "article.tex" using GapUnblockJB777.Proofs
