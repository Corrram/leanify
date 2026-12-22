import GapUnblockJB726.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB726.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB726 "article.tex" using GapUnblockJB726.Proofs
