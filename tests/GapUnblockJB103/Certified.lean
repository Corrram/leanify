import GapUnblockJB103.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB103.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB103 "article.tex" using GapUnblockJB103.Proofs
