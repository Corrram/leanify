import GapUnblockJB503.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB503.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB503 "article.tex" using GapUnblockJB503.Proofs
