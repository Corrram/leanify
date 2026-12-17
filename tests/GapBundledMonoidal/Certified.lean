import GapBundledMonoidal.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBundledMonoidal.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBundledMonoidal "article.tex" using GapBundledMonoidal.Proofs
