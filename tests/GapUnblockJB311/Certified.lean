import GapUnblockJB311.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB311.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB311 "article.tex" using GapUnblockJB311.Proofs
