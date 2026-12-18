import GapUnblockJB266.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB266.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB266 "article.tex" using GapUnblockJB266.Proofs
