import GapUnblockJB188.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB188.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB188 "article.tex" using GapUnblockJB188.Proofs
