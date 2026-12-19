import GapUnblockJB857.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB857.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB857 "article.tex" using GapUnblockJB857.Proofs
