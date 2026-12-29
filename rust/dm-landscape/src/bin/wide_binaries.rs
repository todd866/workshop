fn main() {
    let rep = dm_landscape::wide_binaries::run_wide_binaries();
    print!("{}", dm_landscape::wide_binaries::format_summary(&rep));
    if let Some(p) = std::env::args().nth(1) {
        dm_landscape::wide_binaries::write_plot_json(std::path::Path::new(&p), &rep)
            .expect("write plot json");
        eprintln!("Wrote plot JSON to {p}");
    }
}
