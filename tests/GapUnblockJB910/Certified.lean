import GapUnblockJB910.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB910.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB910 "article.tex" using GapUnblockJB910.Proofs
