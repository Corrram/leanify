import GapUnblockJB888.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB888.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB888 "article.tex" using GapUnblockJB888.Proofs
