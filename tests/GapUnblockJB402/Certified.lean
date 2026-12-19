import GapUnblockJB402.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB402.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB402 "article.tex" using GapUnblockJB402.Proofs
