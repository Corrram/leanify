import GapUnblockJB654.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB654.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB654 "article.tex" using GapUnblockJB654.Proofs
