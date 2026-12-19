import GapUnblockJB460.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB460.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB460 "article.tex" using GapUnblockJB460.Proofs
