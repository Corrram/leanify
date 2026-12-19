import GapUnblockJB817.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB817.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB817 "article.tex" using GapUnblockJB817.Proofs
