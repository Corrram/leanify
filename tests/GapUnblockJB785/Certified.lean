import GapUnblockJB785.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB785.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB785 "article.tex" using GapUnblockJB785.Proofs
