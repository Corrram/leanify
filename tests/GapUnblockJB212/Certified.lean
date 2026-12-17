import GapUnblockJB212.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB212.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB212 "article.tex" using GapUnblockJB212.Proofs
