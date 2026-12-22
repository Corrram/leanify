import GapUnblockJB759.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB759.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB759 "article.tex" using GapUnblockJB759.Proofs
