import GapUnblockJB477.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB477.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB477 "article.tex" using GapUnblockJB477.Proofs
