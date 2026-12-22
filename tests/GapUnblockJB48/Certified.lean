import GapUnblockJB48.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB48.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB48 "article.tex" using GapUnblockJB48.Proofs
