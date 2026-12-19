import GapUnblockJB934.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB934.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB934 "article.tex" using GapUnblockJB934.Proofs
