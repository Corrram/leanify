import GapUnblockJB582.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB582.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB582 "article.tex" using GapUnblockJB582.Proofs
